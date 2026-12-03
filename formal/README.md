# Lean 4 Formalization (`formal/`)

Standalone Lean 4 (`v4.36.0`) and Mathlib (`v4.36.0`) formalization of the coefficient reductions, 42-reaction polyhedral cone, cubic Routh--Hurwitz criterion, and certified multistable witnesses.

## Scope

- `ZeroOneCRNT/Basic.lean` — 49-reaction universe, mass-action vector field, polynomial Jacobian, `standard_reaction_count = 49`, and the five-reaction degenerate continuum.
- `ZeroOneCRNT/Reduction.lean` — exact `49 -> 21 -> 15` coefficient reductions, global positive `x`-elimination, and Schur-complement identity `det J_21 = -det J_F / D_1`.
- `ZeroOneCRNT/Cone42.lean` — `standard_reaction_count42 = 42` and exact polyhedral cone equivalence (`equiv_42_cone`: `a_3 <= b_6 + c_6`, `b_3 <= a_6 + c_5`, `c_3 <= a_5 + b_5`).
- `ZeroOneCRNT/WitnessM5.lean` — classical cubic Routh--Hurwitz spectral theorem (`routhHurwitz_charpoly_root_re_neg`), universal spectral equivalence `det J_f < 0 <->` all characteristic roots have strictly negative real part on all `Coeff21` fields (`det_neg_iff_charpoly_root_re_neg`), and a 21-reaction integer-rate tristable witness.
- `ZeroOneCRNT/MinimalWitnesses.lean` — seven-reaction bistable (four equilibria) and eight-reaction tristable (five equilibria) witnesses in `U_49`.
- `ZeroOneCRNT/Cone42Witness.lean` — minimal seven-reaction (`exists_cone42_m7_four_nondeg_pos_ss_bistable`, max rate 12, with reverse reconstruction `cone42M7_pos_ss_iff`), minimal eight-reaction (`exists_cone42_m8_five_nondeg_pos_ss_tristable`, max integer rate 2,830), and archived eleven-reaction (`exists_cone42_m11_five_nondeg_pos_ss_tristable`) witnesses in `U_42`.
- `ZeroOneCRNT.lean` — entry point printing `#print axioms` on all 79 audited declarations during the build. `reproduce.sh` checks that every reported dependency belongs to `{propext, Classical.choice, Quot.sound}` and that the reports match the named declarations exactly.

## Completeness for the two restricted witnesses

`exists_cone42_m7_exactly_four_pos_ss_bistable` enumerates all positive equilibria of the fixed seven-reaction network in increasing $x$ order. `exists_cone42_m8_exactly_five_pos_ss_tristable` does the same for the fixed eight-reaction network in increasing $z$ order. Both theorems match every positive zero of the original field to a unique point in the list. They certify nondegeneracy and classify the Jacobians at all listed points.

The reverse reconstruction identifies each positive equilibrium with a root of a nonzero quartic or quintic. The previously certified brackets supply four or five distinct projected roots. The respective polynomial degree bounds then exhaust the projected roots, and reconstruction determines the remaining coordinates. Global reaction-count minimality is established by the exact exclusion replays described in `EXCLUSION_GUIDE.md`.

## Build

```bash
cd formal
lake exe cache get
lake build ZeroOneCRNT
```
