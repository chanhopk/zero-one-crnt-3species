# Canonical witnesses

The source count is the number of distinct reactant complexes with positive outgoing rates. The steady-state counts refer to distinct nondegenerate positive equilibria. Stability and eigenvalues refer to the original mass-action ODE.

| Witness | Universe | Reactions | Sources | Positive roots | Stable | Evidence | Replay from the project root |
|---|---:|---:|---:|---:|---:|---|---|
| [Five-source maximum](witness_m5_sources5_roots2.json) | 42 | 5 | 5 | 2 | 1 | T1, T2 | `./reproduce.sh --witness witness_m5_sources5_roots2` |
| [Six-source maximum (full universe)](witness_m7_sources6_roots4.json) | 49 | 7 | 6 | 4 | 2 | T1, T2, [T3 reference](../formal/ZeroOneCRNT/MinimalWitnesses.lean) | `./reproduce.sh --witness witness_m7_sources6_roots4` |
| [Six-source minimal maximum (restricted universe)](witness_cone42_m7_roots4.json) | 42 | 7 | 6 | 4 | 2 | T1, T2, [T3 exact coverage](../formal/ZeroOneCRNT/Cone42Witness.lean#L734) | `./reproduce.sh --witness witness_cone42_m7_roots4` |
| [Full-universe maximum and tristability](witness_m8_sources7_roots5_tristable.json) | 49 | 8 | 7 | 5 | 3 | T1, T2, [T3 reference](../formal/ZeroOneCRNT/MinimalWitnesses.lean) | `./reproduce.sh --witness witness_m8_sources7_roots5_tristable` |
| [Restricted-universe minimal maximum and tristability](witness_cone42_m8_roots5_tristable.json) | 42 | 8 | 7 | 5 | 3 | T1, T2, [T3 exact coverage](../formal/ZeroOneCRNT/Cone42Witness.lean#L452) | `./reproduce.sh --witness witness_cone42_m8_roots5_tristable` |
| [Restricted-universe eleven-reaction tristability](witness_cone42_m11_roots5_tristable.json) | 42 | 11 | 7 | 5 | 3 | T1, T2, [T3 reference](../formal/ZeroOneCRNT/Cone42Witness.lean) | `./reproduce.sh --witness witness_cone42_m11_roots5_tristable` |
| [Zero-mixed maximum](witness_zero_mixed_m12_roots3.json) | 42 | 12 | 7 | 3 | 2 | T1, T2 | `./reproduce.sh --witness witness_zero_mixed_m12_roots3` |
| [One-mixed maximum](witness_one_mixed_m11_roots3.json) | 42 | 11 | 7 | 3 | 2 | T1, T2 | `./reproduce.sh --witness witness_one_mixed_m11_roots3` |

T1 certifies the listed roots with HomotopyContinuation.jl and checks the unscaled Jacobian using Arb intervals. T2 certifies the total positive root count with rational elimination and root isolation, and computes exact Routh–Hurwitz signs. Each witness contains the reaction list, 21 coefficients, rational isolating bounds, determinant enclosures and 50-digit eigenvalue approximations.

The T3 references are `ZeroOneCRNT.exists_m7_four_nondeg_pos_ss_bistable`, `ZeroOneCRNT.exists_cone42_m7_exactly_four_pos_ss_bistable`, `ZeroOneCRNT.exists_m8_five_nondeg_pos_ss_tristable`, `ZeroOneCRNT.exists_cone42_m8_exactly_five_pos_ss_tristable`, and `ZeroOneCRNT.exists_cone42_m11_five_nondeg_pos_ss_tristable`. The promoted reactions and rates were matched to the Lean declarations. These theorems certify the listed equilibria and their Routh–Hurwitz classifications. The two restricted exact-coverage declarations also show that every positive equilibrium appears in the corresponding list. All eight canonical witnesses plus the exact symbolic proofs (five-source, zero/one-mixed, six-reaction exclusion, seven-reaction closure, and joint $(r,s)$ classification) and the full Lean 4 build pass `./reproduce.sh`.

`./reproduce.sh --skip-lean` runs both numerical and exact replays on all eight witnesses and checks the exact computations for the five-source, zero-mixed, one-mixed, six-reaction exclusion, seven-reaction closure, and joint $(r,s)$ bounds. `./reproduce.sh` additionally runs the `lake build ZeroOneCRNT` command.
