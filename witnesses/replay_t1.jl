include(joinpath(@__DIR__, "..", "search", "numerical", "phase2_common.jl"))

function replay_canonical(path)
    witness = read_json(path)
    reactions = parse_reactions(witness.reactions)
    starts = [parse.(Float64, r.coordinates_50d) for r in witness.roots]
    roots, certificate, physical = certify_network(reactions, starts;
        minimum_count = witness.num_positive_nondegenerate)
    @assert mass_action(physical) == mass_action(reactions) "Replay must use the unscaled ODE"
    @assert length(roots) == witness.num_positive_nondegenerate == certificate.distinct_positive
    @assert stable_count(roots) == witness.num_stable
    @assert certificate.candidates_not_certified == certificate.positive_with_inconclusive_determinant == 0
    for root in roots
        matching = filter(witness.roots) do expected
            all(zip(root.interval, expected.box)) do (ball, interval)
                parse(EXACT, ball.lower) <= parse(EXACT, interval[2]) &&
                    parse(EXACT, interval[1]) <= parse(EXACT, ball.upper)
            end
        end
        @assert length(matching) == 1 "T1 interval must identify a unique T2 equilibrium"
        expected = only(matching)
        @assert root.routh_hurwitz.classification == expected.stability
        @assert sign(parse(EXACT, root.det_jacobian_interval.lower)) == expected.det_j_sign
    end
    println("T1 $(witness.id): $(length(roots)) positive nondegenerate, $(stable_count(roots)) stable")
    (
        method = "HomotopyContinuation.certify with Arb interval Jacobians",
        julia_version = string(VERSION),
        homotopy_continuation_version = string(pkgversion(HC)),
        certified = length(roots), stable = stable_count(roots), certificate,
    )
end

length(ARGS) >= 2 || error("Usage: replay_t1.jl REPORT WITNESS...")
report = Dict(basename(path) => replay_canonical(path) for path in ARGS[2:end])
write_json(ARGS[1], report)
