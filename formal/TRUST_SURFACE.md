# Trust Surface — Project 001

What a human must read to trust the Lean results. Everything else is checked by the Lean kernel: `lake build ZeroOneCRNT`, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), no `sorry`, no `native_decide`.

**Status:** Frozen 2026-12-04. Full build of `ZeroOneCRNT`: 6,056 jobs, 426 axiom reports, all within the standard set, zero warnings. Signed by the author (§4).

## 1. Definitions

| Object | Lean definition | Paper wording | Check |
|---|---|---|---|
| Species, complexes, reactions | `Basic.lean`: `Complex := Fin 8` (zero-one complexes over A,B,C), `StdReaction` = reactant (molecularity ≤ 2) with a different product | §2: quadratic zero-one reactions, universe `U₄₉` | 49 reactions proved (`standard_reaction_count`) |
| Restricted universe | `Cone42.lean`: `StdReaction42` = product molecularity ≤ 2 | `U₄₂` | 42 reactions proved |
| Mass-action field | `Basic.lean`: `f κ u` = Σ κₑ · (product − reactant) · reactant monomial | Eq. (1) | — |
| Nondegenerate positive steady state | `IsNondegeneratePosSS κ u`: `u` positive, `f κ u = 0`, `det J ≠ 0` | §2 | full-dimensional networks, so no conservation-law quotient |
| Coefficient form | `Reduction.lean`: `Coeff21`, `coeffOfRates`. `StabilityCeilingDynamics.lean`: `physicalField` | §3, 21 coefficients | equivalence with rates proved (`sound_49_to_21`, `surjective_21_to_49`). The physical Fréchet Jacobian is `J21` (`physicalField_jac`). |
| Local asymptotic stability | `StabilityCeilingDynamics.lean`: `AsymptoticallyStableIn F U p` = equilibrium in `U`, Lyapunov stable, attracting a ball, with forward solutions staying in `U` | locally asymptotically stable positive steady state, singular ones included | physical time, physical field |

## 2. Main statements

| Paper | Lean declaration | Hypotheses beyond the paper's |
|---|---|---|
| Thm 1.1 reductions, cone, determinant–Hurwitz equivalence | `sound_49_to_21`, `equiv_42_cone`, `schur_jacobian`, `det_neg_iff_charpoly_root_re_neg` | none |
| Thm 1.2 witnesses (exactly 4 and 5 positive equilibria in `U₄₂`) | `exists_cone42_m7_exactly_four_pos_ss_bistable`, `exists_cone42_m8_exactly_five_pos_ss_tristable` | none |
| Thm 1.2–1.3 exclusion steps | `projectedEliminant_roots_eq_of_five`, `physical_projectedEliminant_newton_of_five`, `MonomialCertificates.check_sound`, `orbit7774721_no_five_positive_steady_states_physical`, `SixReactionCertificate.no_four_positive_steady_states_physical` | none (per-orbit funnel is `T2`) |
| Thm 1.4 equilibrium bound (≤ 3 with at most one cross term) | `LowMixed.physical_encard_le_three` | `DegreeFacts`, `SardFacts`, `SevenMonomialBound` |
| Thm 1.4 stability bound with at most one cross term | `StabilityCeilingLowMixed.at_most_two_attractors_at_most_one_cross` | `DegreeFacts`, `LocalFlowExistence`, `SardFacts`, `SevenMonomialBound` |
| Thm 1.5 stability ceiling (≤ 3 attractors, singular included) | `StabilityCeilingUniversal.attractor_encard_le_three` | `DegreeFacts`, `LocalFlowExistence`, `SardFacts`, `SevenMonomialBound` |
| Thm 1.5 attainment in `U₄₂` | `StabilityCeilingUniversal.cone42_attains_three_attractors` | `HurwitzLinearization` |
| Thm 1.5 `det B > 0` ⇒ ≤ 2 attractors | `StabilityCeilingUniversal.attractor_encard_le_two_of_positive_quadratic_det` | `DegreeFacts`, `LocalFlowExistence`, `SardFacts`, `SevenMonomialBound`. Lean proves the two positive endpoint signs and equality of the crossing counts. |
| §7.2 at most two regular positive equilibria with positive determinant | `StabilityCeilingUniversal.positive_det_encard_le_two` | `SardFacts`, `SevenMonomialBound` |
| §7.2 exclusion of `(3,0)` and `(5,2)` with singular equilibria allowed | `StabilityCeilingJoint.regular_encard_le_attractor_encard_add_two` | `HurwitzLinearization`, `SardFacts`, `SevenMonomialBound` |
| det J < 0 ⇔ regular attractor (physical) | `StabilityCeilingFlowIndex.regular_attractor_iff_det_neg` | `HurwitzLinearization`, `LocalFlowExistence`, `DegreeFacts` |
| §7.3 (2,2) counterexample | `SingularAlternationWitness.exists_exact_singular_alternation_witness`, `SingularAlternationDynamics.physical_middle_charpoly` | none |
| Joint table, all-regular connected-graph case in the given species order | `StabilityCeilingJoint.joint_table_of_regular_connected_graph` | `DegreeFacts`, `LocalFlowExistence`, `HurwitzLinearization`, `SardFacts`, `SevenMonomialBound`. Requires an all-regular field and an actual connected `PositiveGraph p` in that order. |
| Joint table, both rows with physical counts | `StabilityCeilingTableDispatch.joint_table`; `joint_table_finite` adds `encard ≤ 5` regular and `encard ≤ 3` attractors, so the `toNat` counts are the true cardinalities | `DegreeFacts`, `LocalFlowExistence`, `HurwitzLinearization`, `SardFacts`, `SevenMonomialBound`, `CenterManifoldExistence`, `CenterManifoldReduction`, `ScalarPhaseLine` |

### Joint table proof and scope

`joint_table` discharges the count premise of `joint_table_of_physical_count_data` for every `Coeff21` field. The two physical sets are finite by the regular-root bound and the attractor cap.

- **Connected graph.** `residual_weighted_roots_le_five` gets the total analytic order from a nonzero coefficient in the shifted degree-five Segre eliminant. The physical center chart, its stable block and transport of trajectories give `physical_singular_attractor_iff_downward_crossing`. Pointwise inversion of the center graph's invariance equation gives the leading term using a `C²` graph. `connected_graph_count_data` derives ordered signs, counts and the multiplicity budget, including regular upward crossings.
- **Exceptional fibers.** A one-sided constant shift removes a repeated vertical or in-fiber zero from a fixed neighborhood, contradicting the local degree of an attractor. `exceptional_fiber_count_data` uses the actual regular equilibria on at most two fibers, with opposite signs on each pair and in the split singleton case.
- **Dispatch.** `rotate_preserves_joint_counts` transfers both physical counts and all-regularity through each cyclic rotation. The missing-sign-group and identically-zero-residual cases both give zero counts.
- **Human proof and remaining scope.** §7 identifies residual order with isolated complex intersection multiplicity and compares center Taylor coefficients. Lean proves the needed conclusions by the real-algebraic eliminant and pointwise center equation above. The ten-pair witness replay and the remaining source-ladder and fixed-reaction minimality arguments have their separate verification scopes.

## 3. Named classical hypotheses

Each is a `def … : Prop` or `structure` passed as an explicit argument, never an `axiom`. Each was checked to be no stronger than its source and is satisfied by the classical object (so the conditional theorems are not vacuous).

| Lean name | Encodes | Source | Check |
|---|---|---|---|
| `LowMixed.DegreeFacts` (`homotopy`, `regular_sum`, `additivity`) | Brouwer degree at 0 on bounded open subsets of ℝ³: homotopy invariance, regular-value formula, additivity | Deimling, *Nonlinear Functional Analysis* (1985), Defs. 2.1 and 2.3, Thm. 3.1 (d2), (d3) | premises at least as strong as the source; the classical degree satisfies all three |
| `LowMixed.SardFacts` | Critical values of a smooth map on an open subset of ℝⁿ into ℝ³ have measure zero | Salamon, *Differential Topology*, Thm. 1.2.1 | standard smooth Sard |
| `LowMixed.SevenMonomialBound` | At most 5 regular real torus zeros for any coefficients on the 7 monomials `1,x,y,z,xy,xz,yz` | Li–Wang, *The BKK root count in Cⁿ* (1996), Thm. 1.1; normalized volume of `[0,1]³∩{x+y+z≤2}` is 5 | regular real torus zeros are isolated complex torus zeros |
| `StabilityCeilingFlow.LocalFlowExistence` | Maximal local flow of a C¹ field on ℝ³: open domain, continuity, derivative, flow property, uniqueness of forward solutions | Teschl, *ODEs and Dynamical Systems*, Thm. 6.1 | checked field by field 2026-12-04 |
| `StabilityCeilingDynamics.HurwitzLinearization` | C¹ field, equilibrium with all Jacobian eigenvalues in Re < 0 ⇒ locally asymptotically stable | Teschl, Thm. 6.10 | Lyapunov's indirect method |
| `StabilityCeilingDynamics.CenterManifoldExistence`, `CenterManifoldReduction` | A `Cⁿ` invariant graph tangent to the one-dimensional center axis for `n ≥ 2`, and transfer of asymptotic stability or instability from the reduced equilibrium, with a stable transverse block and a block-diagonal linear part | Wiggins, *Ordinary Differential Equations*, §10.1, Thms. 5 and 6(i); for the `C²` case used, Carr, *Applications of Centre Manifold Theory* (1981), Ch. 1, Thms. 1 and 2(a) (the paper cites Carr) | Used in `physical_singular_attractor_iff_downward_crossing`. Lean checks the stable block, the linear shear and the chart trajectory transport. [Source](https://math.libretexts.org/Bookshelves/Differential_Equations/Ordinary_Differential_Equations_%28Wiggins%29/10%3A_Center_Manifold_Theory/10.01%3A_Center_Manifold_Theory) |
| `StabilityCeilingSingular.ScalarPhaseLine` | A scalar equilibrium of a field that is `C¹` near zero is locally asymptotically stable exactly when the field is strictly positive immediately to its left and strictly negative immediately to its right. | Olver, *Nonlinear Ordinary Differential Equations*, §4, Thm. 4.4 | The author's notes state this sign criterion. `scalar_attractor_of_leading_order_iff` derives the odd-order and negative-coefficient criterion in Lean from that input. [Source](https://www-users.cse.umn.edu/~olver/ln_/odq.pdf#page=21) |

## 4. Sign-off

- Author: Chan Ho Park, 2026-12-04. I have read §§1–3 and confirm that the Lean definitions match the paper's objects, that each main statement in §2 matches the cited theorem of the paper with exactly the listed hypotheses, and that each named hypothesis in §3 is no stronger than its cited source and is satisfied by the classical object.
