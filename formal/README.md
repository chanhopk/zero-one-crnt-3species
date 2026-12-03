# Lean 4 formalization

The standalone package pins Lean and Mathlib to `v4.36.0`. Build from this directory.

```sh
lake exe cache get
lake build ZeroOneCRNT
```

Local release preparation. The aggregate Lean source sync and standalone replay are pending.

## T3

- [Basic, reductions, and the restricted cone](ZeroOneCRNT/Reduction.lean) cover the mass-action field, coefficient reductions, positive elimination, and the Schur determinant identity. [WitnessM5](ZeroOneCRNT/WitnessM5.lean) establishes the spectral determinant–Hurwitz equivalence at positive equilibria.
- [Cone42Witness](ZeroOneCRNT/Cone42Witness.lean) gives the complete positive-equilibrium lists of the fixed seven- and eight-reaction restricted witnesses in `exists_cone42_m7_exactly_four_pos_ss_bistable` and `exists_cone42_m8_exactly_five_pos_ss_tristable`. The original Jacobians are strictly Hurwitz at two and three points, respectively. [FiveSourceWitness](ZeroOneCRNT/FiveSourceWitness.lean) gives the complete list for Table 5. [SingularAlternationDynamics](ZeroOneCRNT/SingularAlternationDynamics.lean) certifies the triple root, transverse spectrum, and cubic coefficient algebra for the physical singular counterexample.
- [SevenSourceCatalog](ZeroOneCRNT/SevenSourceCatalog.lean), [SpeciesRelabeling](ZeroOneCRNT/SpeciesRelabeling.lean), and [StoichiometricFilters](ZeroOneCRNT/StoichiometricFilters.lean) cover the catalog and structural filters. [SegreProjection](ZeroOneCRNT/SegreProjection.lean) and [SegreNewton](ZeroOneCRNT/SegreNewton.lean) cover the eliminants, multiplicities, signs, and Newton inequalities. [MonomialCertificates](ZeroOneCRNT/MonomialCertificates.lean) proves checker soundness. [ExclusionCertificates](ZeroOneCRNT/ExclusionCertificates.lean) and [SixReactionCertificate](ZeroOneCRNT/SixReactionCertificate.lean) prove two representative physical-rate exclusions.

## Conditional T3

The module prepared for final integration, `LowMixed`, proves `physical_encard_le_three` for fields with at most one active cross-bimolecular production term. The proof uses Mathlib's implicit function theorem and three named hypotheses.

- `DegreeFacts` supplies Brouwer degree, homotopy invariance, additivity, and the regular-zero determinant-sign sum at target zero. [Deimling, Definitions 2.1 and 2.3 and Theorem 3.1](https://djvu.online/file/Oh3BXOAqapepc)
- `SardFacts` supplies measure-zero critical values for the analytic maps used to select the regular shifts. [Salamon, Theorem 1.2.1](https://people.math.ethz.ch/~salamon/PREPRINTS/difftop.pdf)
- `SevenMonomialBound` specializes the isolated complex torus root bound to the common seven-monomial support of normalized volume five and to its simple real torus zeros. [Li–Wang, Theorem 1.1](https://www.math.kth.se/math/GRU/2007.2008/SF2716/PAPERS/BKK.Li.pdf)

## Replay boundaries

The [exclusion guide](../EXCLUSION_GUIDE.md) documents the T2 per-orbit replay. The [entry point](ZeroOneCRNT.lean) supplies the release's exact expected set of `#print axioms` reports. [The replay](../reproduce.sh) checks that the build emits each named report exactly once and that all reported axioms belong to `{propext, Classical.choice, Quot.sound}`.
