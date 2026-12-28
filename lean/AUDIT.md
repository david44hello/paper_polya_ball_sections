# Kernel axiom audit

Lean reported dependencies for 55 distinct declarations in 55 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 2.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `Drum.sharpCount_proof` | 50 | `Classical.choice`, `Quot.sound`, `propext` |
| `Polya.Ellipsoid.formOperator_symmetric` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `Polya.Paper.A1_1_ball` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `Polya.Paper.A1_1_convex` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `Polya.Paper.A1_1_planar` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `Polya.Paper.A1_1_two_long` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `Polya.Paper.A1_2` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `Polya.Paper.A1_3` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `Polya.Paper.A1_4` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `Polya.Paper.A5_1` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `Polya.Paper.A8_1` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `Polya.Paper.affine_three` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `Polya.Paper.ball_estimate` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `Polya.Paper.ball_sections` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `Polya.Paper.dilation` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `Polya.Paper.ellipsoids` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `Polya.Paper.ellipsoids_three` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `Polya.Paper.products` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `Polya.Paper.scale_positive` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `Polya.Paper.stability` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `Polya.Paper.thin_products` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `Polya.Polytope.polytope_three` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `Polya.Polytope.uniform_expansion` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `Polya.Spectral.Projection.lift_add` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `Polya.Spectral.Projection.lift_smul` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `Polya.Spectral.Projection.testMem` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `Polya.Spectral.Projection.unweightMem` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `Polya.Spectral.dilate_open` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `Polya.Spectral.finite_spectrum` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `Polya.Stationary.continuous_rescaledHemisphere` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `Polya.Stationary.memLp_bdd_mul_L2Euc` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `Polya.Stationary.norm_rescaledHemisphere_le` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `Polya.Stationary.times_add` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `Polya.Stationary.times_bound` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `Polya.Stationary.times_smul` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `Stacks.Abel.Powers.law` | 58 | `Classical.choice`, `Quot.sound`, `propext` |
| `Stacks.Ball.exists_supportedH1_ne_zero` | 39 | `Classical.choice`, `Quot.sound`, `propext` |
| `Stacks.Ball.formulations` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `Stacks.Ball.tendsto_normalized_multiplier` | 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `Stacks.Joint.lemma_B4_1` | 52 | `Classical.choice`, `Quot.sound`, `propext` |
| `Stacks.Moment.chordLaw_moment` | 55 | `Classical.choice`, `Quot.sound`, `propext` |
| `Stacks.Moment.gradient` | 53 | `Classical.choice`, `Quot.sound`, `propext` |
| `Stacks.Odd.lemma_4_1` | 43 | `Classical.choice`, `Quot.sound`, `propext` |
| `Stacks.Paper.A4_1_limit` | 48 | `Classical.choice`, `Quot.sound`, `propext` |
| `Stacks.Paper.A4_1_ray` | 49 | `Classical.choice`, `Quot.sound`, `propext` |
| `Stacks.Paper.A6_1` | 40 | `Classical.choice`, `Quot.sound`, `propext` |
| `Stacks.Paper.A8_1_three` | 41 | `Classical.choice`, `Quot.sound`, `propext` |
| `Stacks.Paper.B4_2` | 54 | `Classical.choice`, `Quot.sound`, `propext` |
| `Stacks.Paper.B5_1` | 42 | `Classical.choice`, `Quot.sound`, `propext` |
| `Stacks.Paper.B7_1` | 56 | `Classical.choice`, `Quot.sound`, `propext` |
| `Stacks.Paper.ball_coefficient_iff` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `Stacks.Paper.planar_count` | 57 | `Classical.choice`, `Quot.sound`, `propext` |
| `Stacks.Radial.interval` | 46 | `Classical.choice`, `Quot.sound`, `propext` |
| `Stacks.Scalar.scalar` | 51 | `Classical.choice`, `Quot.sound`, `propext` |
| `Stacks.Solid.variation` | 47 | `Classical.choice`, `Quot.sound`, `propext` |
