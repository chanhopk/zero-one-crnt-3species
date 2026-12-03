# Three-Species Quadratic Zero-One Chemical Reaction Networks

Reproducibility archive, certified witnesses, exact rational exclusion certificates, and standalone Lean 4 formalization accompanying:

> **Chan Ho Park**, *Sharp Bounds, Structural Dichotomies, and Tristability in Three-Species Quadratic Zero-One Reaction Networks* (Department of Chemistry, Sejong University; ORCID: [0009-0008-9127-6243](https://orcid.org/0009-0008-9127-6243)).

## Verification Scope

The archive uses four clearly separated verification layers.

- **Lean 4 formalization (`formal/`):** Formalizes the `49 -> 21 -> 15` coefficient reductions, the `U_42` realizability cone, global `x`-elimination and the Schur determinant identity, the five-reaction degenerate continuum, and the cubic Routh–Hurwitz criterion. At positive equilibria of any `Coeff21` field, Lean proves `det J_f < 0 <-> Hurwitz`. It verifies the ordered, nondegenerate equilibria and spectral checks of the explicit integer-rate witnesses. For the restricted seven- and eight-reaction witnesses, the verified lists contain every positive equilibrium, with exactly four and five equilibria, respectively. The original Jacobians are strictly Hurwitz at two and three of these equilibria. The build audits 79 declarations with `#print axioms`, allows only `propext`, `Classical.choice`, and `Quot.sound`, and contains zero `sorry`.
- **Exact rational/symbolic computation (`witnesses/`, `search/`, `proofs/`):** Replays all eight canonical witnesses over exact rationals, verifies the 16,807 five-source assignments and zero/one-mixed polytopes, proves `m_min(4) = 7` (`m6_s6_exclude.py`, 137,935 six-source orbits) and `m_min(5) = 8` (`m7_s7_enumerate.py`, `m7_s7_close46.py`, `7^7 = 823,543` seven-source networks) across all positive real rates, and verifies all ten attainable `(r, s)` pairs in `U_42` (`verify_joint_rs.py --read-only`).
- **Interval-arithmetic certification (`witnesses/replay_t1.jl`, `julia/`):** Independently certifies all eight canonical witnesses using `HomotopyContinuation.jl` and Arb interval Jacobians.
- **Analytic proofs (manuscript):** Supply the BKK upper bound of five, ODE linearization from strict Routh--Hurwitz inequalities, and the Brouwer-degree exterior-root proof of the `(3,3,5,5)` cross-bimolecular threshold.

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
# Default replay, including the Lean axiom allowlist check for 79 declarations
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
