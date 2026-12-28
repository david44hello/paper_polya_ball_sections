-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Stacks.AngularProfiles
public import Stacks.Targets

@[expose] public noncomputable section
open Drum MeasureTheory Set
namespace Stacks.Paper

/-!
# Strict counting from round sections

The direct proof on the full complex form space uses the first nonzero
Taylor degree of a pair of Fourier transforms. Angular integration against
a homogeneous polynomial of that degree reduces stationarity to one pair
of real profiles. The test and the selected moment each contribute a
factor of the radial variable to that degree. The resulting dimension is
the original dimension plus twice the degree.
-/

variable {n d : ℕ}

/-- Theorem 1.3, with all radii, centers, cutoffs and complex inputs. -/
theorem ball_estimate (hn : 1 ≤ n) : Ball.Estimate n :=
  Angular.ball_estimate hn (Angular.profiles hn)

/-- Theorem 1.1 in both forms. The eigenvalue count is closed. -/
theorem ball_sections (hd : 2 ≤ d) {U : Set (Euc d)} (hu : IsFiniteVolOpen U)
    (hb : Ellipsoid.BallSections U) :
    Ellipsoid.StrictCount U ∧ Ellipsoid.StrictEigenvalues U :=
  (Compression.cardinality (ball_estimate (by omega : 1 ≤ d-1)) hd U hu hb).conclusions
    (by omega) hu

/-- Corollary 1.2 for a positive definite quadratic form with equal
middle eigenvalues. -/
theorem ellipsoids (hd : 3 ≤ d) {Q : QuadraticForm ℝ (Euc d)} (hp : Q.PosDef)
    (hm : Ellipsoid.MiddleEqual hd (Ellipsoid.eigenvalues (Ellipsoid.formOperator_symmetric Q)))
    (z : Euc d) :
    Ellipsoid.StrictCount (Ellipsoid.formEllipsoid Q z) ∧
    Ellipsoid.StrictEigenvalues (Ellipsoid.formEllipsoid Q z) :=
  Ellipsoid.corollary (Compression.cardinality (ball_estimate (by omega : 1 ≤ d-1))) hd hp hm z

/-- Corollary 1.2 in three dimensions has no condition on the spectrum. -/
theorem ellipsoids_three {Q : QuadraticForm ℝ (Euc 3)} (hp : Q.PosDef) (z : Euc 3) :
    Ellipsoid.StrictCount (Ellipsoid.formEllipsoid Q z) ∧
    Ellipsoid.StrictEigenvalues (Ellipsoid.formEllipsoid Q z) :=
  Ellipsoid.corollary_three (Compression.cardinality (ball_estimate (by decide : 1 ≤ 2))) hp z

/-- The three-dimensional count for arbitrary invertible affine images. -/
theorem affine_three (T : Euc 3 ≃ₗ[ℝ] Euc 3) (z : Euc 3) :
    Ellipsoid.StrictCount ((fun x => T x + z) '' Metric.ball (0 : Euc 3) 1) :=
  Ellipsoid.strictCount_affine_image_three
    (Compression.counting (ball_estimate (by decide : 1 ≤ 2))) T z

/-- Corollary A8.1 with the limiting ellipsoid estimate discharged. -/
theorem stable (hd : 3 ≤ d) (loc : Stretch.LocalPatches d)
    (hb : Splitting.Comparisons d) : Stretch.Stable d :=
  corollary_A8_1 hd loc hb (ball_estimate (by omega))

end Stacks.Paper
