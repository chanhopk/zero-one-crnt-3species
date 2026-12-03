# Three-Species Quadratic Zero-One Chemical Reaction Networks

Reproducibility archive, certified witnesses, exact rational exclusion certificates, and standalone Lean 4 formalization accompanying:

> **Chan Ho Park**, *Sharp Bounds, Structural Dichotomies, and Tristability in Three-Species Quadratic Zero-One Reaction Networks* (Department of Chemistry, Sejong University; ORCID: [0009-0008-9127-6243](https://orcid.org/0009-0008-9127-6243)).

Local release preparation. The aggregate Lean source sync and standalone replay are pending.

## Verification Scope

- **T3 · Lean 4.** The library checks the coefficient reductions, the restricted realizability cone, the Schur identity, and the determinant–Hurwitz equivalence at positive equilibria. It certifies explicit witnesses, including the complete positive-equilibrium lists for the restricted seven- and eight-reaction witnesses, the Table 5 network, and the algebra and spectrum of the singular `(2,2)` counterexample. It also verifies the catalog counts, relabeling and rate normalization, rank and positive-kernel filters, Segre fiber multiplicities, coefficient sign and Newton inequalities, rational certificate soundness, and complete physical-rate exclusions for orbit `7774721` and one six-reaction orbit.
- **Conditional T3 · Lean 4 with named hypotheses.** Theorem 1.4's upper bound for zero or one active cross-bimolecular production term is formalized assuming Brouwer degree, Sard's theorem, and the isolated torus root bound for the seven-monomial support. The proof covers regularization, both exterior-root cases, parity, counting, and transport to physical rates. See the [Lean scope and assumptions](formal/README.md).
- **T2 · Exact symbolic replay.** Python replays the eight canonical witnesses and the ten `(r,s)` witnesses, checks the five-source and low-mixed polytope calculations, and verifies the per-orbit rational certificates for the six- and seven-reaction exclusions. The full seven-reaction replay also regenerates and independently cross-checks the catalog and its mixed-volume and generic-degree filters. See the [exclusion guide](EXCLUSION_GUIDE.md).
- **T1 · Certified numerical replay.** Julia independently certifies the eight canonical witnesses using HomotopyContinuation.jl and Arb interval Jacobians.

The [Lean entry point](formal/ZeroOneCRNT.lean) names the declarations included in the exact-set axiom audit. The replay checks that each named declaration has one report and that all reported dependencies belong to the standard Lean allowlist.

## Prerequisites & Installation

1. **Python (>= 3.11):**
   ```bash
   python3 -m venv .venv && source .venv/bin/activate
   pip install numpy scipy sympy mpmath matplotlib
   ```
2. **Julia (>= 1.13, tested on 1.13.4; Manifest format 2.1):**
   ```bash
   julia --project=julia -e 'using Pkg; Pkg.instantiate()'
   ```
3. **Lean 4 (`v4.36.0`, via `elan`):**
   ```bash
   (cd formal && lake exe cache get)
   ```

## Reproduction Commands

```bash
# Default replay, including an exact-set check of the Lean axiom reports
./reproduce.sh

# Computational replay without invoking Lean
./reproduce.sh --skip-lean

# Full seven-reaction exclusion from scratch (all 7^7 networks + Bernstein cross-check + closure)
./reproduce.sh --full-m7 --skip-lean

# Replay a single canonical witness
./reproduce.sh --witness witness_cone42_m8_roots5_tristable
```

The [exclusion guide](EXCLUSION_GUIDE.md) explains the six- and seven-reaction
certificates and gives the exact replay commands.

## License

MIT License — see [LICENSE](LICENSE).
