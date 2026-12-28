<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

Seven main results are proved without additional hypotheses. The other four are proved given the six cited analytic inputs listed below. There are no custom Lean axioms.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Lean’s kernel checked the proofs. | Passed |
| nanoda | An independent kernel checked the exported proofs. | Passed |
| Comparator | The proved theorems match their stated Lean declarations. | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_polya_ball_sections/
<!-- LIVE-LINKS-END -->

Theorem numbers as in version 3 of the paper.

# Pólya’s (1954) Drum Conjecture Holds for Every Solid Stacked from Round Disks, Including Every 3D Ellipsoid

Dave Goel

The paper’s link is on the [front page of this repository](https://github.com/david44hello/paper_polya_ball_sections).

The six smooth inputs are formulations of Ivrii’s local one-term trace, spectral cluster and first Riesz mean estimates, the normal trace bound for the Dirichlet graph norm, and results on wave measures and generalized rays by Burq, Dehman and Le Rousseau. They include uniformity along sequences of domains where specified. The guide explains how the sources yield these hypotheses. The six statements are explicit external hypotheses of the corresponding Lean theorems. They are not proved here. There are no custom axiom declarations or assumed computer checks.

The [comparison statements](RegistryChallenge.lean) include 34 declarations. Of these, 25 are proved without additional assumptions and 9 are proved given the six hypotheses above. The 21 result declarations comprise 12 direct and 9 conditional results. The other 13 declarations are proved helpers used in definitions. The planar counting estimate needed for the convex and polytope arguments follows from Theorem 1.1 inside the proof library. The open proof slots belong only to that comparison file. The [claim map](CLAIM_MAP.tsv) identifies the proofs and supporting results. The [guide](WHAT_TO_READ.md) gives the exact input statements, conventions and differences from the manuscript.

## Results

For Dirichlet eigenvalues the count includes the endpoint, with multiplicities. The frequency is k > 0 and the energy is k². The eigenvalue indices begin at one. Each open set has finite positive volume, and each open factor has positive dimension. In Part A smooth sets are bounded, the dimension is at least two and the compact families are nonempty. In dimension d the conjectured volume bound is c_d times the volume times k^d, where c_d is the volume of the unit ball divided by (2π)^d. A strict count bound means the count is smaller at every positive frequency. The form estimate in Theorem 1.3 also allows k = 0.

In Part A the axes are the singular values of the stretching map. A long axis is large relative to the smallest singular value s. Write V for the volume of the image and N(k) for its count. The rescaled deficit is `(1 + sk)(c_d − N(k)/(V k^d))`. For the polytope bound, the inradius takes the place of s.

In Part B the volume deficit is `V − N(k)/(c_d k^d)`. The resolvent loss L(t) is the infimum over smooth compactly supported real tests v of the integral of `(1 − v)² + t‖∇v‖²` on the domain. Both quantities use the full volume. For a product of A and B in total dimension d, put `t = d/(12k²)`. Write X for the loss of A at t times the volume of B, and Y for the loss of B at t times the volume of A.

| Result | Scope | Additional inputs |
| --- | --- | --- |
| Theorem 1.1 | Strict count and eigenvalue inequalities in dimension at least two on open sets of finite positive volume with almost every perpendicular section in one direction empty or a ball. Centers and radii may vary. | None |
| Corollary 1.2 | All translated ellipsoids in dimension three. In higher dimensions the corollary assumes that the ordered eigenvalues of the positive definite defining form agree except possibly at the two extremes. | None |
| Theorem 1.3 | Strict quadratic form estimate for every nonzero Dirichlet input on a ball in positive dimension, including cutoff zero. The library also proves sharpness of the coefficient. | None |
| Theorem A1.1 | Sufficient stretching gives a uniform positive lower bound on the rescaled deficit. For compact smooth families in dimension at least three it suffices that the second largest singular value be large relative to the smallest. A large ratio of the largest to the smallest suffices for compact smooth convex families in dimension three, compact smooth planar families, or the unit ball in any dimension at least two. | Smooth inputs |
| Theorems A1.2 and A1.3 | Uniform two-term Weyl asymptotics in dimension at least two with smallest singular value one. For compact smooth families both the frequency and the largest singular value diverge independently. For ellipsoids only the frequency diverges. | Smooth inputs |
| Theorem A1.4 | For d ≥ 2, equivalence of the non-strict half-order Riesz inequality on nonempty bounded convex open sets in dimension d−1, the fixed smooth convex stretching assertion in dimension d and its uniform rescaled deficit bound on compact families. | Smooth inputs |
| Theorem A1.5 | For bounded full-dimensional open convex polytopes in dimension at least two with bounded facet count, the two-term expansion holds as frequency times inradius tends to infinity. In three dimensions the rescaled deficit has a positive lower bound for large scaled volume or large aspect ratio. In three dimensions each facet bound also gives a common index from which the strict inequality holds. | None |
| Theorem B1.1 | For products of at least 16 open sets of finite positive volume the volume deficit is at least 1/1000 of the positive resolvent loss at time d/(12k²). Each factor has positive dimension. | None |
| Theorem B1.2 | Assume A has dimension at least two. If its volume deficit is nonnegative at all positive frequencies up to k, the product deficit is at least (X + Y)/17. The bound (X + Y)/24 holds if the deficit of A stays above or at minus its order-one mean deficit divided by 2000 over this range. When both dimensions are at least two the bound max(X − 15Y, Y − 15X) holds without either condition. | None |
| Theorem B1.3 | First factor dimension at least one and second at least two. In a fixed unit direction, let P be the finite integral of the perimeters of perpendicular sections of the second factor. The criterion assumes that the Cheeger constant of the first factor is at least 32P divided by the volume of the second. Then the product deficit is at least X/8, which is positive. The explicit positive dilation range includes its upper endpoint. | None |
| Proposition A5.1 and Corollary A8.1 | For a nonempty compact smooth family, 1 ≤ q < d and smallest singular value one, let the lower bound on the q-th largest singular value tend to infinity. The infimum of the rescaled deficits tends to the infimum of the profiles with at least q long directions. If each such profile is positive at every positive frequency, the limit is positive. In dimension at least three, uniform stability for smooth sets sufficiently near the unit ball when the longest to shortest axis ratio is large or the second longest to second shortest ratio is near one, including every invertible map in dimension three. | Smooth inputs |

The development takes alternative routes. It does not separately verify the continuous matrix differential equation of Lemma 5.1 or Lemma A2.1 for all admissible limiting geometries. The proof uses a discrete phase count and proves the needed limits for the specific models from the smooth inputs. It does not claim the full cutoff-dependent discrepancy estimate or the arbitrary-order reflected parametrix estimate in Section A2.

## How to verify

Install Git, Python 3 and Lean through elan. The toolchain and Lake manifest fix Lean 4.37.1 and the dependency revisions. From this directory run

```sh
./scripts/check.sh
```

The command checks the statement hashes, scans the Lean sources, builds the proofs, then checks the axiom dependencies of the mapped declarations. Its successful final line is `PASS Build, source scan and mapped declaration audit.` Use `lake comparator` separately on Linux with bubblewrap for the comparison. The comparison tests the correspondence between two Lean files. A reader still needs to check the mathematical statements against the paper.

## Credits and rights

Jonathan Ho’s formalization of Brunn–Minkowski contributes to the explicit scale result. The proof of regularity of almost every slice uses OpenAI’s formalization of Morse–Sard from Lean Pool. See the [notices](../NOTICE) and [license](../LICENSE) for prior work and the terms that apply. Copyright (C) Dave Goel 2026–now. The new original Lean files and documentation in this distribution are licensed under CC BY-NC-SA 4.0. Earlier grants and third-party terms are preserved.
