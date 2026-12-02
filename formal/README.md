# Lean 4 Formalization (`formal/`)

Standalone Lean 4 (`v4.36.0`) and Mathlib (`v4.36.0`) formalization of the coefficient reductions, 42-reaction polyhedral cone, cubic Routh--Hurwitz criterion, and certified multistable witnesses.

## Scope

- `ZeroOneCRNT/Basic.lean` — 49-reaction universe, mass-action vector field, polynomial Jacobian, `standard_reaction_count = 49`, and the five-reaction degenerate continuum.
- `ZeroOneCRNT/Reduction.lean` — exact `49 -> 21 -> 15` coefficient reductions, global positive `x`-elimination, and Schur-complement identity `det J_21 = -det J_F / D_1`.
- `ZeroOneCRNT/Cone42.lean` — `standard_reaction_count42 = 42` and exact polyhedral cone equivalence (`equiv_42_cone`: `a_3 <= b_6 + c_6`, `b_3 <= a_6 + c_5`, `c_3 <= a_5 + b_5`).
- `ZeroOneCRNT/WitnessM5.lean` — classical cubic Routh--Hurwitz spectral theorem (`routhHurwitz_charpoly_root_re_neg`), universal spectral equivalence `det J_f < 0 <->` all characteristic roots have strictly negative real part on all `Coeff21` fields (`det_neg_iff_charpoly_root_re_neg`), and a 21-reaction integer-rate tristable witness.
- `ZeroOneCRNT/MinimalWitnesses.lean` — seven-reaction bistable (four equilibria) and eight-reaction tristable (five equilibria) witnesses in `U_49`.
- `ZeroOneCRNT/Cone42Witness.lean` — minimal seven-reaction (`exists_cone42_m7_four_nondeg_pos_ss_bistable`, max rate 12, with reverse reconstruction `cone42M7_pos_ss_iff`), minimal eight-reaction (`exists_cone42_m8_five_nondeg_pos_ss_tristable`, max integer rate 2,830), and archived eleven-reaction (`exists_cone42_m11_five_nondeg_pos_ss_tristable`) witnesses in `U_42`.
- `ZeroOneCRNT.lean` — entry point printing `#print axioms` on all 77 audited declarations during build (`reproduce.sh` enforces exact 1-to-1 coverage of all 77 declarations using only `[propext, Classical.choice, Quot.sound]`).

## Build

```bash
cd formal
lake exe cache get
lake build ZeroOneCRNT
```
