include("common.jl")

const RNG_SEED = 150049
const SOLVER_SEED = UInt32(RNG_SEED)
const STRATEGIES = ("interior", "sparse", "seed_anchored", "comparison_zero_mixed", "comparison_42")
const IDENTITY_SCALE = (1.0, 1.0, 1.0)
const ZERO_ONE_42 = [(r, p) for (r, p) in UNIVERSE if p != 8]

Base.@kwdef struct Sample
    parameters::Vector{Float64}
    coordinate_scale::NTuple{3,Float64} = IDENTITY_SCALE
    row_scale::NTuple{3,Float64} = IDENTITY_SCALE
    source_seed::Union{Nothing,String} = nothing
    source_extension_size::Union{Nothing,Int} = nothing
    reactions_42::Union{Nothing,Vector{Reaction{Float64}}} = nothing
end

function negative_control()
    # With D = (z+1)(z+2), the first two equations give x = (z-1/3)/D
    # and y = z/D. Substitution into the third gives prod(z-k, k=1:5)/D^2.
    coefficients = EXACT[
         0  0   1  0    0   3  -3
        -1 -6   9  0    0   0   1
       -21 54 144  1 -540   0   0
    ]
    system = ode_system(coefficients)
    result = solve(system; seed = SOLVER_SEED, show_progress = false, catch_interrupt = false)
    roots, certification = certified_positives(system, result, coefficients)
    @assert length(roots) == certification.distinct_positive == 5 "$certification"
    for (root, k) in zip(sort(roots; by = root -> root.point[3]), 1:5)
        d = (k + 1)*(k + 2)
        exact_root = ((3*k - 1)//(3*d), k//d, k//1)
        @assert all(parse(EXACT, b.lower) <= v <= parse(EXACT, b.upper)
                    for (v, b) in zip(exact_root, root.interval))
    end
    println("Negative control: 5 certified distinct positive nondegenerate roots")
    report = (
        tier = "T1", monomial_order = ("1", "x", "y", "z", "xy", "xz", "yz"),
        coefficients_exact = [rational_string.(row) for row in eachrow(coefficients)],
        num_positive_steady_states = length(roots), certification, steady_states = roots,
    )
    write_json(joinpath(RUN_DIR, "negative_control.json"), report)
    report
end

function parameter_system()
    @var a[0:6] b[0:6] c[0:6]
    parameters = vcat(a, b, c)
    System(vector_field(parameters); variables = XYZ, parameters)
end

function generic_start(system, rng)
    parameters = randn(rng, ComplexF64, 21)
    for group in GROUPS
        parameters[group] ./= sum(parameters[group])
    end
    result = solve(system; target_parameters = parameters, start_system = :polyhedral,
                   seed = SOLVER_SEED, show_progress = false, catch_interrupt = false)
    starts = solutions(result)
    @assert length(starts) == HC.ntracked(result) == 5 && HC.nfailed(result) == 0
    parameters, starts
end

function random_weights(rng, n)
    rand(rng, Bool) ? randexp(rng, n) : exp.(-rand(rng, n) .* rand(rng, (4.0, 12.0, 24.0)))
end

function simplex_sample(rng; sparse = false, zero_mixed = false)
    permitted = zero_mixed ? setdiff(1:21, TRIMOLECULAR) : collect(1:21)
    if sparse
        # Include each individual mixed term and strata where several are active.
        required = zero_mixed ? Int[] : shuffle(rng, collect(TRIMOLECULAR))[1:rand(rng, 1:3)]
        active = copy(required)
        for group in GROUPS
            isempty(intersect(group, active)) && push!(active, rand(rng, intersect(group, permitted)))
        end
        available = shuffle(rng, setdiff(permitted, active))
        append!(active, available[1:rand(rng, 0:14-length(active))])
    else
        active = permitted
    end
    parameters = zeros(21)
    parameters[active] = random_weights(rng, length(active))
    Sample(parameters = normalize_groups!(parameters))
end

function full_42_sample(rng)
    # Sample actual 42-universe reactions, then add inflows/outflows so every
    # positive and negative coefficient group sums exactly to one at (1,1,1).
    # Positive coordinate/row scales are one, so the resulting ODE is physical.
    active = shuffle(rng, ZERO_ONE_42)[1:rand(rng, 4:42)]
    weights = random_weights(rng, length(active))
    budget = rand(rng) * (GRID - length(active))
    counts = max.(1, round.(Int, weights .* (budget / sum(weights))))
    reactions = [Reaction(r, p, k / GRID) for ((r, p), k) in zip(active, counts)]
    parameters = basis_parameters(mass_action(reactions))
    for group in GROUPS
        r, p = BASIS[first(group)]
        remaining = 1 - sum(parameters[group])
        @assert remaining >= 0
        if remaining > 0
            i = findfirst(reaction -> (reaction.reactant, reaction.product) == (r, p), reactions)
            if isnothing(i)
                push!(reactions, Reaction(r, p, remaining))
            else
                reactions[i] = Reaction(r, p, reactions[i].rate + remaining)
            end
            parameters[first(group)] += remaining
        end
    end
    @assert mass_action(reactions) == mass_action(basis_reactions(parameters))
    Sample(; parameters, reactions_42 = reactions)
end

struct SeedAnchor
    id::String
    sample::Sample
    scaled_fluxes::Vector{Reaction{Float64}}
    available_basis::Vector{Tuple{Int,Int}}
end

function seed_anchors()
    data = JSON3.read(read(SEED_FILE, String))
    anchors = SeedAnchor[]
    for seed in data.seeds
        physical = parse_reactions(seed.reactions)
        coefficients = mass_action(physical)
        system = ode_system(coefficients)
        result = solve(system; seed = SOLVER_SEED, show_progress = false, catch_interrupt = false)
        roots, _ = certified_positives(system, result, coefficients)
        @assert length(roots) == seed.expected_num_positive_nondegenerate
        free = setdiff(BASIS, [(r.reactant, r.product) for r in physical])
        for root in roots
            terms = monomials(root.point)
            scaled = [Reaction(r.reactant, r.product, Float64(r.rate)*terms[r.reactant]) for r in physical]
            parameters = basis_parameters(mass_action(scaled))
            positive_group_sums = [sum(parameters[GROUPS[i]]) for i in (1, 3, 5)]
            # Use power-of-two unit changes to preserve exact dyadic rates on lifting.
            sample = Sample(
                parameters = normalize_groups!(parameters),
                coordinate_scale = Tuple(pow2_scale.(root.point)),
                row_scale = Tuple(pow2_scale.(positive_group_sums)),
                source_seed = String(seed.id),
            )
            push!(anchors, SeedAnchor(String(seed.id), sample, scaled, free))
        end
    end
    anchors
end

pow2_scale(value) = exp2(round(log2(value)))

function seed_extension(rng, anchor)
    # Extend the original six-reaction list in scaled flux coordinates, then
    # project its 21 coefficients onto the simplex. This preserves the coefficient
    # support but can change the relative contributions of multispecies reactions.
    available = anchor.available_basis
    extensions = rand(rng, 1:6)
    preferred = [BASIS[i] for i in TRIMOLECULAR if BASIS[i] in available]
    selected = rand(rng) < 0.85 ? shuffle(rng, preferred)[1:min(extensions, rand(rng, 1:length(preferred)))] :
                                Tuple{Int,Int}[]
    append!(selected, shuffle(rng, setdiff(available, selected))[1:extensions-length(selected)])
    sigma = rand(rng, (0.03, 0.15, 0.55, 1.5))
    base = [Reaction(r.reactant, r.product, r.rate * exp(sigma * randn(rng))) for r in anchor.scaled_fluxes]
    scale = exp10(-6 * rand(rng)) * sum(r.rate for r in anchor.scaled_fluxes)
    add = [Reaction(r, p, scale * exp(-5 * rand(rng))) for (r, p) in selected]
    parameters = basis_parameters(mass_action(vcat(base, add)))
    Sample(
        parameters = normalize_groups!(parameters), coordinate_scale = anchor.sample.coordinate_scale,
        row_scale = anchor.sample.row_scale, source_seed = anchor.id,
        source_extension_size = length(base) + length(add),
    )
end

function nearby(rng, source)
    q = source.parameters .* exp.(randn(rng, 21) .* rand(rng, (0.015, 0.08, 0.25, 0.8)))
    inactive = findall(iszero, q)
    if !isempty(inactive) && rand(rng) < 0.35
        preferred = intersect(inactive, TRIMOLECULAR)
        i = rand(rng, isempty(preferred) ? inactive : preferred)
        q[i] = exp10(-6 * rand(rng))
    end
    Sample(
        parameters = normalize_groups!(q), coordinate_scale = source.coordinate_scale,
        row_scale = source.row_scale, source_seed = source.source_seed,
    )
end

function physical_lift(sample)
    parameters = EXACT.(sample.parameters)
    @assert all(>=(0), parameters) && all(g -> sum(parameters[g]) == 1, GROUPS)
    coordinate_scale = EXACT.(collect(sample.coordinate_scale))
    row_scale = EXACT.(collect(sample.row_scale))
    rates = parameters .* repeat(row_scale; inner = 7) ./ scale_monomials(coordinate_scale)
    reactions = basis_reactions(rates)
    coefficients = verify_lift(parameters, reactions; coordinate_scale, row_scale)
    if !isnothing(sample.reactions_42)
        @assert all(r -> r.product != 8, sample.reactions_42)
        @assert EXACT.(mass_action(sample.reactions_42)) == coefficients
    end
    (; parameters, coordinate_scale, row_scale, reactions, coefficients)
end

function certify_sample(sample, approximations)
    lift = physical_lift(sample)
    system = ode_system(lift.coefficients)
    starts = [u .* Float64.(lift.coordinate_scale) for u in approximations]
    roots, certification = certified_positives(system, starts, lift.coefficients)
    if length(roots) < count(approximately_positive, approximations) && length(roots) < 4
        result = solve(system; seed = SOLVER_SEED, show_progress = false, catch_interrupt = false)
        retry_roots, retry_certification = certified_positives(system, result, lift.coefficients)
        if length(retry_roots) > length(roots)
            roots, certification = retry_roots, retry_certification
        end
    end
    roots, certification, lift
end

function candidate_record(sample, roots, certification, lift; strategy, index)
    @assert length(roots) < 4 || any(r -> sum(EXPONENTS[:, r.reactant]) == 2, lift.reactions)
    q = rational_string.(lift.parameters)
    coordinates = rational_string.(lift.coordinate_scale)
    rows = rational_string.(lift.row_scale)
    id = bytes2hex(sha256(join(vcat(q, coordinates, rows), ",")))[1:16]
    path = joinpath(@__DIR__, "candidates", id * ".json")
    data = (
        id, tier = "T1", strategy, sample_index = index, source_seed = sample.source_seed,
        source_extension_size = sample.source_extension_size,
        params_21d = Dict(zip(PARAM_NAMES, q)),
        params_15d = Dict(PARAM_NAMES[j] => q[j] for group in GROUPS for j in group[1:end-1]),
        omitted_params = PARAM_NAMES[last.(GROUPS)],
        coordinate_scale = coordinates, row_scale = rows,
        reactions_49 = reaction_json.(lift.reactions),
        reactions_42 = isnothing(sample.reactions_42) ? nothing : reaction_json.(sample.reactions_42),
        num_positive_steady_states = length(roots),
        num_stable = count(root -> root.stable, roots),
        certification, steady_states = roots,
        replay_command = lab_command("search_15d.jl", "--replay", path),
    )
    (; path, data)
end

function replay(path)
    data = JSON3.read(read(path, String))
    parameters = [parse(EXACT, data.params_21d[Symbol(name)]) for name in PARAM_NAMES]
    coordinates = parse.(EXACT, data.coordinate_scale)
    rows = parse.(EXACT, data.row_scale)
    reactions = parse_reactions(data.reactions_49)
    coefficients = verify_lift(parameters, reactions; coordinate_scale = coordinates, row_scale = rows)
    @assert any(r -> sum(EXPONENTS[:, r.reactant]) == 2, reactions)
    if data.reactions_42 !== nothing
        comparison = parse_reactions(data.reactions_42)
        @assert all(r -> r.product != 8, comparison)
        @assert mass_action(comparison) == coefficients
    end
    system = ode_system(coefficients)
    saved_points = [Float64.(root.point) for root in data.steady_states]
    roots, _ = certified_positives(system, saved_points, coefficients)
    @assert length(roots) == data.num_positive_steady_states >= 4
    @assert count(root -> root.stable, roots) == data.num_stable
    println("$(data.id): replay certified $(length(roots)) positive nondegenerate roots")
end

approximately_positive(root) = all(v -> isfinite(v) && real(v) > 0 &&
                                     abs(imag(v)) <= 1e-8 * max(abs(real(v)), 1.0), root)

Base.@kwdef mutable struct SearchStats
    histogram::Vector{Int} = zeros(Int, 6)
    paths_failed::Int = 0
    samples_with_failed_paths::Int = 0
    near_boundary_solutions::Int = 0
    singular_solutions::Int = 0
    positive_candidates::Int = 0
    unconfirmed_candidates::Int = 0
    max_certified::Int = 0
    best_certified::Union{Nothing,NamedTuple} = nothing
    attempts_at_best::Vector{Int} = zeros(Int, 6)
    elapsed_seconds::Float64 = 0.0
    counts_by_active_basis::Vector{Int} = zeros(Int, 22)
    counts_by_mixed_terms::Vector{Int} = zeros(Int, 4)
    counts_by_extension_size::Vector{Int} = zeros(Int, 13)
    root_count_changes::Int = 0
    local_path_solves::Int = 0
end

function evaluate!(sample, result, stats; strategy, index, candidates)
    approximations = solutions(result; only_nonsingular = false)
    apparent = filter(approximately_positive, approximations)
    count_positive = length(apparent)
    @assert count_positive <= 5
    stats.histogram[count_positive + 1] += 1
    failures = HC.nfailed(result)
    stats.paths_failed += failures
    stats.samples_with_failed_paths += failures > 0
    stats.near_boundary_solutions += count(u -> minimum(real.(u)) < 1e-8, apparent)
    stats.singular_solutions += HC.nsingular(result)
    stats.counts_by_active_basis[count(>(0), sample.parameters) + 1] += 1
    stats.counts_by_mixed_terms[count(j -> sample.parameters[j] > 0, TRIMOLECULAR) + 1] += 1
    if !isnothing(sample.source_extension_size)
        stats.counts_by_extension_size[sample.source_extension_size + 1] += 1
    end
    # Check every >=4-root screen, plus early examples of each new strategy record.
    is_candidate = count_positive >= 4
    check_record = count_positive > stats.max_certified && stats.attempts_at_best[count_positive + 1] < 12
    if is_candidate || check_record
        stats.attempts_at_best[count_positive + 1] += 1
        roots, certification, lift = certify_sample(sample, approximations)
        if length(roots) > stats.max_certified || length(roots) >= 4
            record = candidate_record(sample, roots, certification, lift; strategy, index)
            if length(roots) > stats.max_certified
                stats.best_certified = record.data
                stats.max_certified = length(roots)
            end
            if length(roots) >= 4
                path = write_json(record.path, record.data)
                push!(candidates, path)
                println("$strategy #$index: $(length(roots)) certified, $path")
            end
        end
        stats.positive_candidates += is_candidate
        stats.unconfirmed_candidates += is_candidate && length(roots) < 4
    end
    count_positive, approximations
end

function fold_score(approximations, parameters)
    coefficients = mass_action(basis_reactions(parameters))
    positive = filter(approximately_positive, approximations)
    minimum((abs(determinant3(jacobian(coefficients, real.(u)))) / (1 + maximum(abs, u))^3
             for u in positive); init = Inf)
end

histogram(values) = Dict(string(i - 1) => n for (i, n) in enumerate(values))
max_observed(stats) = something(findlast(>(0), stats.histogram), 1) - 1

function statistics(stats)
    evidence = stats.best_certified
    best = isnothing(evidence) ? nothing : (
        sample_index = evidence.sample_index, params_21d = evidence.params_21d,
        coordinate_scale = evidence.coordinate_scale, row_scale = evidence.row_scale,
        reactions_49 = evidence.reactions_49, reactions_42 = evidence.reactions_42,
        certification = evidence.certification, steady_states = evidence.steady_states,
    )
    (
        evaluated = sum(stats.histogram), observed_histogram = histogram(stats.histogram),
        max_observed = max_observed(stats), max_certified = stats.max_certified,
        candidates_screened = stats.positive_candidates, unconfirmed_candidates = stats.unconfirmed_candidates,
        paths_failed = stats.paths_failed, samples_with_failed_paths = stats.samples_with_failed_paths,
        near_boundary_approximate_positive_endpoints = stats.near_boundary_solutions,
        singular_endpoints = stats.singular_solutions, elapsed_seconds = stats.elapsed_seconds,
        active_basis_reactions = histogram(stats.counts_by_active_basis),
        active_mixed_terms = histogram(stats.counts_by_mixed_terms),
        seed_extension_size_before_normalization = histogram(stats.counts_by_extension_size),
        observed_root_count_changes_on_seed_walk = stats.root_count_changes,
        local_parameter_continuation_solves = stats.local_path_solves,
        best_certified_example = best,
    )
end

function run_search(samples_per_strategy)
    started = time_ns()
    control = negative_control()
    rng = Xoshiro(RNG_SEED)
    system = parameter_system()
    p, starts = generic_start(system, rng)
    anchors = seed_anchors()
    # Reuse the same parameter homotopy and tracker allocations used by
    # solve(system, starts; start_parameters=p, target_parameters=q).
    tracker, _ = HC.solver_startsolutions(system, starts; start_parameters = p,
        target_parameters = first(anchors).sample.parameters, seed = SOLVER_SEED, show_progress = false)
    local_tracker, _ = HC.solver_startsolutions(system, starts; start_parameters = p,
        target_parameters = first(anchors).sample.parameters, seed = SOLVER_SEED, show_progress = false)
    gamma = cis(0.71)
    stats = Dict(name => SearchStats() for name in STRATEGIES)
    candidates = Set{String}()
    for (j, anchor) in enumerate(anchors)
        q = anchor.sample.parameters
        result = solve(system, starts; start_parameters = p, target_parameters = q, seed = SOLVER_SEED,
                       show_progress = false, threading = false, catch_interrupt = false)
        n, _ = evaluate!(anchor.sample, result, stats["seed_anchored"]; strategy = "seed_anchored",
                         index = j, candidates)
        @assert n >= 3 "Normalized seed anchor $(anchor.id) lost a root"
    end
    walk = fill!(Vector{Union{Nothing,NamedTuple}}(undef, length(anchors)), nothing)
    setup_seconds = (time_ns() - started) / 1e9
    scan_start = time_ns()
    for i in 1:samples_per_strategy
        anchor_index = mod1(i, length(anchors))
        anchor = anchors[anchor_index]
        for (j, strategy) in enumerate(STRATEGIES)
            # Half the comparison budget is reserved for the requested zero-mixed slice.
            (j == 4 && isodd(i) || j == 5 && iseven(i)) && continue
            iteration_start = time_ns()
            state = strategy == "seed_anchored" ? walk[anchor_index] : nothing
            local_step = !isnothing(state) && rand(rng) < 0.7
            sample = if strategy == "interior"
                simplex_sample(rng)
            elseif strategy == "sparse"
                simplex_sample(rng; sparse = true)
            elseif strategy == "seed_anchored"
                local_step ? nearby(rng, state.sample) : seed_extension(rng, anchor)
            elseif strategy == "comparison_zero_mixed"
                simplex_sample(rng; sparse = rand(rng, Bool), zero_mixed = true)
            else
                full_42_sample(rng)
            end
            s = stats[strategy]
            q = sample.parameters
            if local_step && length(state.approximations) == 5
                HC.parameters!(local_tracker, gamma .* state.sample.parameters, q)
                result = solve(local_tracker, state.approximations; show_progress = false,
                               threading = false, catch_interrupt = false)
                s.local_path_solves += 1
                # Sparse endpoints or failed local paths may hide returning branches.
                # Fall back to the full generic start whenever the local solve is incomplete.
                use_generic = length(solutions(result)) < 5 || HC.nfailed(result) > 0
                if use_generic && count(approximately_positive, solutions(result; only_nonsingular = false)) >= 4
                    evaluate!(sample, result, SearchStats(); strategy, index = i + length(anchors), candidates)
                end
            else
                use_generic = true
            end
            if use_generic
                HC.target_parameters!(tracker, q)
                result = solve(tracker, starts; show_progress = false, threading = false, catch_interrupt = false)
            end
            n, approximations = evaluate!(sample, result, s; strategy,
                index = i + (strategy == "seed_anchored" ? length(anchors) : 0), candidates)
            if strategy == "seed_anchored"
                score = fold_score(approximations, q)
                if local_step
                    s.root_count_changes += n != state.n
                end
                if !local_step || n > state.n || (n == state.n && score <= state.score)
                    walk[anchor_index] = (; sample, approximations = solutions(result), n, score)
                end
            end
            s.elapsed_seconds += (time_ns() - iteration_start) / 1e9
        end
        if i % 5000 == 0 || i == samples_per_strategy
            println("$i/$samples_per_strategy rounds, $(round((time_ns() - scan_start) / 1e9; digits=1)) s, " *
                    "max certified $(maximum(s.max_certified for s in values(stats)))")
        end
    end
    summary = (
        tier = "T0", rng_seed = RNG_SEED, samples_per_strategy, setup_seconds,
        sweep_seconds = (time_ns() - scan_start) / 1e9,
        elapsed_seconds = (time_ns() - started) / 1e9,
        git_commit = readchomp(`git -C $LAB rev-parse HEAD`),
        source_sha256 = Dict(name => bytes2hex(open(sha256, joinpath(@__DIR__, name)))
                             for name in ("common.jl", "search_15d.jl", "verify_seeds.jl")),
        julia_version = string(VERSION), homotopy_continuation_version = string(pkgversion(HC)),
        julia_threads = Threads.nthreads(), normalized_seed_anchors = length(anchors),
        negative_control_certified_roots = control.num_positive_steady_states,
        evaluated = sum(sum(s.histogram) for s in values(stats)),
        observed_histogram = histogram(sum(s.histogram for s in values(stats))),
        max_observed = maximum(max_observed, values(stats)),
        max_certified = maximum(s.max_certified for s in values(stats)),
        strategy = Dict(name => statistics(stats[name]) for name in STRATEGIES),
        candidate_files = sort!(collect(candidates)),
        notes = (
            "Histograms count approximate HC endpoints meeting the real/positive screening tolerance. Degeneracy, near-boundary endpoints and path failures can affect these counts.",
            "An observed change on a seed walk is a numerical signal; the search does not certify bifurcation locations.",
            "The actual 42-reaction universe can have nonzero a3, b3 and c3 through coupled reactions, e.g. B+C -> A+B. The zero-mixed comparison is a subset.",
            "The seed-extension sizes refer to original networks before projection to the normalized simplex. Group normalization can change relative effects of multispecies reactions.",
            "Normalization preserves positive roots and nondegeneracy. Stability is evaluated on the exported physical mass-action vector field.",
        ),
        replay_command = lab_command("search_15d.jl", "--samples-per-strategy", string(samples_per_strategy)),
    )
    path = write_json(joinpath(RUN_DIR, "summary.json"), summary)
    write_manifest(path, RUN_DIR, summary.replay_command, RNG_SEED)
    println("Observed histogram: $(summary.observed_histogram), max certified: $(summary.max_certified)")
end

if abspath(PROGRAM_FILE) == @__FILE__
    if length(ARGS) == 2 && ARGS[1] == "--replay"
        replay(ARGS[2])
    elseif isempty(ARGS) || (length(ARGS) == 2 && ARGS[1] == "--samples-per-strategy")
        n = isempty(ARGS) ? 12000 : parse(Int, ARGS[2])
        n >= 1 || error("The sample budget must be positive.")
        run_search(n)
    else
        error("Usage: search_15d.jl [--samples-per-strategy N | --replay candidate.json]")
    end
end
