# Electronic supplementary material

Chan Ho Park · *Sharp Bounds, Structural Dichotomies, and Tristability in Three-Species Quadratic Zero-One Reaction Networks*

**[T2: Exact Symbolic] Online Resource 1** (`ESM_1.csv`) gives one row for each of the 46 seven-reaction closure orbits, including the five in the restricted universe. **[T2: Exact Symbolic] Online Resource 2** (`ESM_2.csv`) gives one row for each of the 151 six-reaction closure orbits, including the 43 in the restricted universe. Each table gives the decoded reaction list and exact certificate data. Fractions in the multiplier expressions are exact.

## Encoding and certificate checks

The species masks are A = 1, B = 2 and C = 4. The mask of a complex is the sum of its species masks, so AB = 3 and ABC = 7. Mask zero is the empty complex. The canonical key is the lexicographically least product-mask tuple under the relevant species permutations, with sources listed in increasing mask order. The full group acts for seven sources. For the six-source representatives with omitted mask 0, 1 or 3, use the stabilizer of the omitted mask. A key `m7:digits` lists all seven product masks. A key `m6:omitted:digits` lists the six product masks for the remaining sources. The smallest universe is U42 if no product has mask 7, and U49 otherwise. U42 rows are also included in the U49 totals.

For a listed projection, use the columns (1, u, v, uv) for the two free coordinates in axis order. Form the signed maximal minors Dᵢ with zero-based column indices and take the Segre eliminant D₀D₃−D₁D₂. For the initial seven-reaction sign screen try both orientations. To combine tests, use only projections whose symbolic leading coefficient has a fixed sign on positive rates. After that orientation, a coefficient test at index i refers to the sign-adjusted coefficient of t^i. In six-reaction projections first remove the maximal common power of t.

In the test column, `|` separates summands or boxes. Square brackets give the exact archive test key, and `×` gives its rational monomial multiplier. A `coefficient` test is strict and a `newton` test is weak. Use rates (1,1,1,p,1,q,r) in seven-source mask order. The corresponding six-source normalization is obtained by the rank-four affine exponent system in §5.4. For six-source tests divide out the common p,q monomial. For seven-source tests divide out the common p,q,r monomial and positive integer content. Reconstruct each listed polynomial over the rationals and sum the weighted tests. Every coefficient must be nonpositive, with a strictly negative coefficient or a positively weighted strict test. The `level` and `shifts` columns retain the archived certificate parameters.

For orbit `m7:1205603`, the reconstructed guard identities in §5.3 contradict the listed weak Newton test. For `m7:3452071`, use the six listed guards and the chart in §5.3. Its four prefix-free boxes cover the closed cube. Interpret a prefix bit as selecting the lower (0) or upper (1) half and cycle through a,b,c. The exact Bernstein maxima in box order 0, 10, 110, 111 are −98055625/561447744, −62115875/280723872, −7277375/35090484 and −60219740205325/739925244444672 in the primitive-polynomial convention of §5.3. Both exceptional rows are proved by these identities and box tests.

## Coverage replay

From the standalone archive root, run:

```sh
python3 -B search/m7_u42_four/m6_s6_exclude.py --replay
./reproduce.sh --full-m7 --skip-lean
```

The six-reaction verifier independently enumerates representatives by omitted source. It compares the ordered residual keys with the archive, checks the saved filter counts, and verifies every rational certificate. The expected totals are 137,935 enumerated orbits and 151 verified certificates for U49, including 54,660 and 43 for U42.

The seven-reaction command regenerates the canonical catalog, checks the positive-kernel and Newton mixed-volume filters (the alternating sum of Euclidean Minkowski-sum volumes), and cross-checks the generic torus degree by the Puiseux and Bernstein face-rank tests. The ordered U49/U42 counts are 137,935/46,800 at enumeration, 136,767/46,468 at rank three, 85,814/31,970 at positive kernel, 50,364/17,459 at two or more cross terms, 26,063/9,948 at mixed volume five, and 15,798/6,432 at generic torus degree five. The coefficient and Newton stages leave 46/5 keys; the closure verifier requires that exact key set and checks the rational combinations, Newton contradiction and four-box certificate. A clean run verifies 44 combinations, one direct Newton contradiction and one four-box certificate, leaving zero residual orbits.

The exact archive inputs are `search/algebraic/m7_s7_close46_certs.json` and `search/m7_u42_four/m6_s6_certs.json`. Run `python3 -B generate_certificates.py --archive-root PATH` from this directory to regenerate the tables from a checkout at PATH. Add `--check` to compare the existing tables byte for byte. This export checks row counts, keys, and multiplier syntax. The exact replay commands above verify the mathematical certificates.

## Canonical witness IDs

The eight IDs used in the verification matrix refer to the files below in the archive's `witnesses/` directory.

| ID | Archive file |
| --- | --- |
| W1 | `witness_m5_sources5_roots2.json` |
| W2 | `witness_m7_sources6_roots4.json` |
| W3 | `witness_cone42_m7_roots4.json` |
| W4 | `witness_m8_sources7_roots5_tristable.json` |
| W5 | `witness_cone42_m8_roots5_tristable.json` |
| W6 | `witness_cone42_m11_roots5_tristable.json` |
| W7 | `witness_zero_mixed_m12_roots3.json` |
| W8 | `witness_one_mixed_m11_roots3.json` |
