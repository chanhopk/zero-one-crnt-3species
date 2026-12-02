include("search_15d.jl")

const PHASE2_DIR = joinpath(PROJECT, "experiments", "runs", "numerical")
const CANDIDATES = joinpath(@__DIR__, "candidates")
const PHASE2_SEED = 240042
const PHASE2_SOLVER_SEED = UInt32(PHASE2_SEED)
const REPLAY_SCRIPT = "search_minimal.jl"

exact_reactions(reactions) = [Reaction(r.reactant, r.product, EXACT(r.rate)) for r in reactions]
float_reactions(reactions) = [Reaction(r.reactant, r.product, Float64(r.rate)) for r in reactions]
read_json(path) = JSON3.read(read(path, String))
make_reactions(pairs, rates) = [Reaction(r, p, k) for ((r, p), k) in zip(pairs, rates)]

function grid_rates(rates)
    step = exp2(ceil(log2(maximum(rates))) - 44)
    [iszero(k) ? 0.0 : max(step, round(k / step) * step) for k in rates]
end

function new_tracker(rng)
    system = parameter_system()
    p, starts = generic_start(system, rng)
    tracker, _ = HC.solver_startsolutions(system, starts; start_parameters = p,
        target_parameters = real.(p), seed = PHASE2_SOLVER_SEED, show_progress = false)
    (; tracker, starts)
end

function track(context, reactions)
    q = basis_parameters(mass_action(reactions))
    for offset in (0, 7, 14)
        row = view(q, offset+1:offset+7)
        scale = maximum(row)
        scale > 0 && (row ./= pow2_scale(scale))
    end
    HC.target_parameters!(context.tracker, q)
    solve(context.tracker, context.starts; show_progress = false, threading = false, catch_interrupt = false)
end

function clear_ode_denominators(reactions)
    exact = exact_reactions(reactions)
    denominator_lcm = foldl(lcm, (denominator(r.rate) for r in exact); init = big(1))
    scaled = [Reaction(r.reactant, r.product, r.rate * denominator_lcm) for r in exact]
    # Use the original exact dyadics when possible, including very large or small rates.
    coefficients = mass_action(exact)
    if all(k -> isfinite(Float64(k)) && EXACT(Float64(k)) == k, coefficients)
        return exact
    end
    # A common time scaling preserves equilibria, nondegeneracy, and stability.
    # For integer-rounding experiments the first branch applies directly.
    coefficients_scaled = mass_action(scaled)
    @assert all(k -> isfinite(Float64(k)) && EXACT(Float64(k)) == k, coefficients_scaled)
    scaled
end

function certify_network(reactions, approximations; minimum_count)
    physical = clear_ode_denominators(reactions)
    coefficients = mass_action(physical)
    system = ode_system(coefficients)
    roots, certificate = certified_positives(system, approximations, coefficients)
    if length(roots) < minimum_count
        res = solve(system; seed = PHASE2_SOLVER_SEED, show_progress = false, catch_interrupt = false)
        retry, retry_cert = certified_positives(system, res, coefficients)
        length(retry) > length(roots) && ((roots, certificate) = (retry, retry_cert))
    end
    roots, certificate, physical
end

stable_count(roots) = count(r -> r.routh_hurwitz.classification == "asymptotically_stable", roots)

function network_record(roots, cert, reactions; id, source, universe=49, zero_mixed=false)
    @assert length(Set((r.reactant, r.product) for r in reactions)) == length(reactions)
    @assert universe == 49 || all(r -> r.product != 8, reactions)
    @assert !zero_mixed || all(iszero, basis_parameters(mass_action(reactions))[collect(TRIMOLECULAR)])
    @assert !isempty(roots) && all(r -> any(>(0), r.point), roots)
    parameters = basis_parameters(mass_action(reactions))
    stable = stable_count(roots)
    path = joinpath(CANDIDATES, id * ".json")
    (
        id, phase = 2, tier = "T1", source, universe, zero_mixed,
        reaction_count = length(reactions), num_positive_steady_states = length(roots),
        num_stable = stable, certified_stability_counts = (
            stable, unstable = count(r -> r.routh_hurwitz.classification == "unstable", roots),
            inconclusive = count(r -> r.routh_hurwitz.classification == "inconclusive", roots),
        ),
        reactions_49 = reaction_json.(reactions),
        exact_unscaled_params_21d = Dict(zip(PARAM_NAMES, rational_string.(parameters))),
        certification = cert, steady_states = roots,
        replay_command = lab_command(REPLAY_SCRIPT, "--replay", path),
    )
end

function phase2_replay(path)
    d = read_json(path)
    physical = parse_reactions(d.reactions_49)
    roots, cert, _ = certify_network(physical, [Float64.(r.point) for r in d.steady_states];
                                     minimum_count = d.num_positive_steady_states)
    @assert length(roots) == d.num_positive_steady_states && stable_count(roots) == d.num_stable
    network_record(roots, cert, physical; id = String(d.id), source = d.source,
                   universe = d.universe, zero_mixed = d.zero_mixed)
    println("$(d.id): Julia replay certified $(length(roots)) positive nondegenerate, $(stable_count(roots)) stable")
end

function project_seeds()
    [parse_reactions(s.reactions) for s in read_json(SEED_FILE).seeds]
end

function phases2_stats()
    (; histogram = zeros(Int, 6), failed = Ref(0), certified = zeros(Int, 6),
       screened = Ref(0), unconfirmed = Ref(0))
end

function evaluate_network(context, reactions, stats)
    result = track(context, reactions)
    approximations = solutions(result; only_nonsingular = false)
    n = count(approximately_positive, approximations)
    stats.histogram[n + 1] += 1
    stats.failed[] += HC.nfailed(result)
    n, approximations
end

function record_check!(stats, n, roots)
    stats.certified[length(roots)+1] += 1
    stats.screened[] += n >= 4
    stats.unconfirmed[] += n >= 4 && length(roots) < 4
end

stat_data(stats) = (
    evaluations = sum(stats.histogram), observed_histogram = histogram(stats.histogram),
    paths_failed = stats.failed[], certified_checks = histogram(stats.certified),
    high_root_screens = stats.screened[], unconfirmed_high_root_screens = stats.unconfirmed[],
)
