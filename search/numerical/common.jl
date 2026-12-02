using HomotopyContinuation
using JSON3
using LinearAlgebra
using Random
using SHA

const HC = HomotopyContinuation
const Arb = HC.Arblib
const PROJECT = normpath(joinpath(@__DIR__, "..", ".."))
const LAB = normpath(joinpath(PROJECT, "..", ".."))
const RUN_DIR = joinpath(PROJECT, "experiments", "runs", "numerical")
const SEED_FILE = joinpath(PROJECT, "literature", "seeds.json")
const COMPLEXES = [
    (), ("A",), ("B",), ("C",), ("A", "B"), ("A", "C"), ("B", "C"), ("A", "B", "C"),
]
const EXPONENTS = [Int(species in complex) for species in COMPLEXES[8], complex in COMPLEXES]
const UNIVERSE = [(r, p) for r in 1:7 for p in 1:8 if r != p]
const BASIS = [
    (1, 2), (3, 5), (4, 6), (7, 8), (2, 1), (5, 3), (6, 4),
    (1, 3), (2, 5), (4, 7), (6, 8), (3, 1), (5, 2), (7, 4),
    (1, 4), (2, 6), (3, 7), (5, 8), (4, 1), (6, 2), (7, 3),
]
const PARAM_NAMES = [string(species, j) for species in ("a", "b", "c") for j in 0:6]
const GROUPS = [offset .+ group for offset in (0, 7, 14) for group in (1:4, 5:7)]
const TRIMOLECULAR = (4, 11, 18)
const EXACT = Rational{BigInt}
const GRID = 1 << 44

@var x y z
const XYZ = [x, y, z]
monomials(u) = [one(u[1]), u[1], u[2], u[3], u[1]*u[2], u[1]*u[3], u[2]*u[3]]

struct Reaction{T}
    reactant::Int
    product::Int
    rate::T
end

function complex_index(species)
    names = Tuple(sort(collect(String, species)))
    index = findfirst(==(names), COMPLEXES)
    isnothing(index) && error("Invalid zero-one complex: $species")
    index
end

function parse_reactions(data)
    [Reaction(complex_index(r.reactant), complex_index(r.product), parse(EXACT, r.rate)) for r in data]
end

reaction_json(r::Reaction) = (
    reactant = COMPLEXES[r.reactant], product = COMPLEXES[r.product],
    rate = rational_string(r.rate),
)

function mass_action(reactions::Vector{Reaction{T}}) where {T}
    coefficients = zeros(T, 3, 7)
    for r in reactions
        @assert (r.reactant, r.product) in UNIVERSE && r.rate > 0
        for i in 1:3
            coefficients[i, r.reactant] +=
                (EXPONENTS[i, r.product] - EXPONENTS[i, r.reactant]) * r.rate
        end
    end
    coefficients
end

function basis_parameters(coefficients)
    out = Vector{eltype(coefficients)}(undef, 21)
    for (j, (r, p)) in enumerate(BASIS)
        species = (j - 1) ÷ 7 + 1
        sign = EXPONENTS[species, p] - EXPONENTS[species, r]
        out[j] = sign * coefficients[species, r]
    end
    @assert all(>=(0), out)
    out
end

function basis_reactions(parameters)
    [Reaction(r, p, k) for ((r, p), k) in zip(BASIS, parameters) if k > 0]
end

function vector_field(parameters)
    terms = monomials(XYZ)
    [sum(parameters[j] * (EXPONENTS[i, p] - EXPONENTS[i, r]) * terms[r]
         for (j, (r, p)) in enumerate(BASIS)) for i in 1:3]
end

function exact_float(value::Rational)
    number = Float64(value)
    @assert isfinite(number) && EXACT(number) == value "Coefficient is not exactly representable"
    number
end

function ode_system(coefficients)
    # Feed HC exact dyadic coefficients, with a checked conversion to its floating input.
    System(exact_float.(coefficients) * monomials(XYZ); variables = XYZ)
end

function scale_monomials(point)
    terms = monomials(point)
    [terms[r] for (r, _) in BASIS]
end

function normalize_groups!(parameters)
    for group in GROUPS
        weights = view(parameters, group)
        total = sum(weights)
        @assert total > 0
        largest = argmax(weights)
        counts = [iszero(value) ? 0 : max(1, round(Int, GRID * (value / total))) for value in weights]
        counts[largest] += GRID - sum(counts)
        @assert counts[largest] > 0
        weights .= counts ./ GRID
    end
    parameters
end

rational_string(value) = rational_string(EXACT(value))
rational_string(value::EXACT) = string(numerator(value), "/", denominator(value))

function write_json(path, data)
    mkpath(dirname(path))
    open(path * ".tmp", "w") do stream
        JSON3.pretty(stream, data)
        println(stream)
    end
    mv(path * ".tmp", path; force = true)
    path
end

function lab_command(script, args...)
    join((("JULIA_NUM_THREADS=4", "julia", "--project=julia", "--startup-file=no",
           joinpath(@__DIR__, script), args...)), " ")
end

function write_manifest(summary_path, run_dir, command, rng_seed)
    python = """
    import json, sys
    from pathlib import Path
    import sys as _sys; from pathlib import Path as _Path
_sys.path.insert(0, str(next(p for p in _Path(__file__).resolve().parents if (p / 'utils' / 'manifest.py').exists())))
from utils.manifest import write_manifest

    summary_path, run_dir, project, command, seed = sys.argv[1:]
    summary = json.loads(Path(summary_path).read_text())
    write_manifest(Path(run_dir), project=project, track="numerical",
                   command=command, seed=int(seed), summary=summary)
    """
    run(`python3 -c $python $summary_path $run_dir $(basename(PROJECT)) $command $rng_seed`)
end

function jacobian(coefficients, u)
    x, y, z = u
    hcat(
        [coefficients[i, 2] + coefficients[i, 5]*y + coefficients[i, 6]*z for i in 1:3],
        [coefficients[i, 3] + coefficients[i, 5]*x + coefficients[i, 7]*z for i in 1:3],
        [coefficients[i, 4] + coefficients[i, 6]*x + coefficients[i, 7]*y for i in 1:3],
    )
end

function determinant3(j)
    j[1,1] * (j[2,2]*j[3,3] - j[2,3]*j[3,2]) -
    j[1,2] * (j[2,1]*j[3,3] - j[2,3]*j[3,1]) +
    j[1,3] * (j[2,1]*j[3,2] - j[2,2]*j[3,1])
end

# Arb's directed lower and upper bounds are exported as exact dyadic rationals.
function bounds(ball)
    Arb.getinterval(BigFloat, ball)
end

function interval_json(ball)
    lo, hi = bounds(ball)
    (lower = rational_string(lo), upper = rational_string(hi))
end

function interval_stability(j, determinant)
    a1 = -(j[1,1] + j[2,2] + j[3,3])
    a2 = (j[1,1]*j[2,2] - j[1,2]*j[2,1]) +
         (j[1,1]*j[3,3] - j[1,3]*j[3,1]) +
         (j[2,2]*j[3,3] - j[2,3]*j[3,2])
    a3 = -determinant
    hurwitz = a1*a2 - a3
    tests = (a1, a2, a3, hurwitz)
    classification = if all(Arb.is_positive, tests)
        "asymptotically_stable"
    elseif any(test -> Arb.is_positive(-test), tests)
        # A strict failure of a cubic Hurwitz inequality implies a RHP eigenvalue here:
        # with all roots in the closed LHP the weak inequalities follow by continuity.
        "unstable"
    else
        "inconclusive"
    end
    (
        classification,
        a1 = interval_json(a1), a2 = interval_json(a2), a3 = interval_json(a3),
        a1_a2_minus_a3 = interval_json(hurwitz),
    )
end

function certified_positives(system, result, coefficients)
    certification = HC.certify(system, result; show_progress = false, threading = false)
    roots = NamedTuple[]
    inconclusive_det = 0
    for certificate in distinct_certificates(certification)
        HC.is_certified(certificate) && HC.is_real(certificate) && HC.is_positive(certificate) || continue

        box = certified_solution_interval(certificate)
        real_box = [real(box[i, 1]) for i in 1:3]
        @assert all(v -> first(bounds(v)) > 0, real_box)
        coefficient_balls = map(k -> Arb.Arb(exact_float(k); prec = precision(certificate)), coefficients)
        interval_jacobian = jacobian(coefficient_balls, real_box)
        interval_det = determinant3(interval_jacobian)
        if Arb.contains_zero(interval_det)
            inconclusive_det += 1
            continue
        end

        point = real.(solution_approximation(certificate))
        numeric_jacobian = jacobian(exact_float.(coefficients), point)
        eigenvalues = eigvals(numeric_jacobian)
        push!(roots, (
            point, certified_real = true, certified_imaginary_coordinates = (0, 0, 0),
            interval = interval_json.(real_box),
            det_jacobian = determinant3(numeric_jacobian),
            det_jacobian_interval = interval_json(interval_det),
            eigenvalues = [(real = real(v), imag = imag(v)) for v in eigenvalues],
            stable = all(v -> real(v) < 0, eigenvalues),
            routh_hurwitz = interval_stability(interval_jacobian, interval_det),
        ))
    end
    sort!(roots; by = r -> Tuple(r.point))
    @assert all(
        any(
            first(bounds_a) > last(bounds_b) || first(bounds_b) > last(bounds_a)
            for (bounds_a, bounds_b) in zip(
                [(parse(EXACT, b.lower), parse(EXACT, b.upper)) for b in roots[i].interval],
                [(parse(EXACT, b.lower), parse(EXACT, b.upper)) for b in roots[j].interval],
            )
        ) for i in eachindex(roots) for j in 1:i-1
    ) "Exported real isolating boxes must be pairwise disjoint"
    roots, (
        distinct = HC.ndistinct_certified(certification),
        distinct_real = HC.ndistinct_real_certified(certification),
        distinct_positive = count(HC.is_positive, distinct_certificates(certification)),
        candidates_not_certified = count(c -> !HC.is_certified(c), HC.certificates(certification)),
        positive_with_inconclusive_determinant = inconclusive_det,
    )
end

function verify_lift(parameters, reactions; coordinate_scale = ones(EXACT, 3), row_scale = ones(EXACT, 3))
    @assert length(reactions) <= 21
    @assert all(>(0), coordinate_scale) && all(>(0), row_scale)
    coefficients = mass_action(reactions)
    # With physical u = coordinate_scale .* v, g(v) = f(u) ./ row_scale.
    g = coefficients .* transpose(monomials(coordinate_scale)) ./ row_scale
    @assert basis_parameters(g) == parameters
    coefficients
end
