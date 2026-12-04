# Lean 4 formalization

The standalone package pins Lean and Mathlib to `v4.36.0`. Build from this directory.

```sh
lake exe cache get
lake build ZeroOneCRNT
```

## T3

- [Basic, reductions, and the restricted cone](ZeroOneCRNT/Reduction.lean) cover the mass-action field, coefficient reductions, positive elimination, and the Schur determinant identity. [WitnessM5](ZeroOneCRNT/WitnessM5.lean) establishes the spectral determinant–Hurwitz equivalence at positive equilibria.
- [Cone42Witness](ZeroOneCRNT/Cone42Witness.lean) gives the complete positive-equilibrium lists of the fixed seven- and eight-reaction restricted witnesses in `exists_cone42_m7_exactly_four_pos_ss_bistable` and `exists_cone42_m8_exactly_five_pos_ss_tristable`. The original Jacobians are strictly Hurwitz at two and three points, respectively. [FiveSourceWitness](ZeroOneCRNT/FiveSourceWitness.lean) gives the complete list for Table 5. [SingularAlternationDynamics](ZeroOneCRNT/SingularAlternationDynamics.lean) certifies the triple root, transverse spectrum, and cubic coefficient algebra for the physical singular counterexample.
- [SevenSourceCatalog](ZeroOneCRNT/SevenSourceCatalog.lean), [SpeciesRelabeling](ZeroOneCRNT/SpeciesRelabeling.lean), and [StoichiometricFilters](ZeroOneCRNT/StoichiometricFilters.lean) cover the catalog and structural filters. [SegreProjection](ZeroOneCRNT/SegreProjection.lean) and [SegreNewton](ZeroOneCRNT/SegreNewton.lean) cover the eliminants, multiplicities, signs, and Newton inequalities. [MonomialCertificates](ZeroOneCRNT/MonomialCertificates.lean) proves checker soundness. [ExclusionCertificates](ZeroOneCRNT/ExclusionCertificates.lean) and [SixReactionCertificate](ZeroOneCRNT/SixReactionCertificate.lean) prove two representative physical-rate exclusions.

## Conditional T3

[LowMixed](ZeroOneCRNT/LowMixed.lean) proves the cap of three nondegenerate positive steady states with at most one active cross-bimolecular production term. [StabilityCeilingLowMixed](ZeroOneCRNT/StabilityCeilingLowMixed.lean) proves the corresponding cap of two attractors, including singular attractors.

[StabilityCeilingUniversal](ZeroOneCRNT/StabilityCeilingUniversal.lean) proves the cap of three attractors for every quadratic zero-one coefficient field and the cap of two when the quadratic coefficient determinant is positive. It also certifies attainment of three attractors in the restricted reaction universe conditional on linearized stability. [StabilityCeilingTableDispatch](ZeroOneCRNT/StabilityCeilingTableDispatch.lean) proves both joint-table exclusions with finite physical counts in `joint_table_finite`. The stronger row assumes all positive equilibria are regular.

The [trust surface](TRUST_SURFACE.md) identifies the named hypotheses used in each theorem. These cover Brouwer degree, Sard's theorem, the BKK bound, local flow existence and uniqueness, linearized stability, center-manifold existence and reduction, and the scalar phase-line criterion. Each hypothesis is an explicit Lean argument.

## Replay boundaries

The [exclusion guide](../EXCLUSION_GUIDE.md) documents the T2 per-orbit replay. The [entry point](ZeroOneCRNT.lean) supplies the release's exact expected set of `#print axioms` reports. [The replay](../reproduce.sh) checks that the build emits each named report exactly once and that all reported axioms belong to `{propext, Classical.choice, Quot.sound}`.
