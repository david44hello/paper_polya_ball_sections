-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.EllipsoidForms
public import Stacks.EllipsoidBounds

@[expose] public section

noncomputable section

namespace Stacks.Ellipsoid

open Drum

variable {d : ℕ}

/-- The counting theorem expressed with the companion's closed count.
This version suffices to transfer the counting inequality itself. -/
def BallSectionCounting (d : ℕ) : Prop :=
  2 ≤ d → ∀ U : Set (Euc d), IsFiniteVolOpen U → BallSections U → StrictCount U

/-- Corollary 1.2 for the ordered spectrum with equal middle entries. -/
theorem strictCount_ellipsoid (counting : BallSectionCounting d) (hd : 3 ≤ d)
    {A : Module.End ℝ (Euc d)} (hA : A.IsSymmetric) (hp : PositiveDefinite A)
    (hm : MiddleEqual hd (eigenvalues hA)) (z : Euc d) :
    StrictCount (ellipsoid A z) :=
  counting (by omega) _ (finiteVolOpen_ellipsoid hA hp (by omega) z)
    (ballSections_ellipsoid hd hA hp hm z)

/-- In dimension three no eigenvalue equalities are required. -/
theorem strictCount_three (counting : BallSectionCounting 3)
    {A : Module.End ℝ (Euc 3)} (hA : A.IsSymmetric) (hp : PositiveDefinite A)
    (z : Euc 3) : StrictCount (ellipsoid A z) :=
  strictCount_ellipsoid counting (by decide) hA hp (middleEqual_three _) z

theorem strictCount_formEllipsoid (counting : BallSectionCounting d) (hd : 3 ≤ d)
    {Q : QuadraticForm ℝ (Euc d)} (hQ : Q.PosDef)
    (hm : MiddleEqual hd (eigenvalues (formOperator_symmetric Q))) (z : Euc d) :
    StrictCount (formEllipsoid Q z) := by
  rw [formEllipsoid_eq]
  exact strictCount_ellipsoid counting hd (formOperator_symmetric Q)
    (formOperator_positive hQ) hm z

theorem strictCount_affine_image_three (counting : BallSectionCounting 3)
    (T : Euc 3 ≃ₗ[ℝ] Euc 3) (z : Euc 3) :
    StrictCount ((fun x => T x + z) '' Metric.ball (0 : Euc 3) 1) := by
  obtain ⟨hv, hs⟩ := affine_image_geometry_three T z
  exact counting (by decide) _ hv hs

/-- Theorem 1.1 as a bound on the cardinality of the closed sublevel set.
See `closedCountBound_iff` for the precise relation to the natural number count. -/
def BallSectionCardinality (d : ℕ) : Prop :=
  2 ≤ d → ∀ U : Set (Euc d), IsFiniteVolOpen U → BallSections U → ClosedCountBound U

/-- Corollary 1.2 in both formulations, for a positive definite quadratic form
with its ordered spectrum. The only analytic input is the cardinality bound. -/
theorem corollary (counting : BallSectionCardinality d) (hd : 3 ≤ d)
    {Q : QuadraticForm ℝ (Euc d)} (hQ : Q.PosDef)
    (hm : MiddleEqual hd (eigenvalues (formOperator_symmetric Q))) (z : Euc d) :
    StrictCount (formEllipsoid Q z) ∧ StrictEigenvalues (formEllipsoid Q z) := by
  obtain ⟨hv, hs⟩ := formEllipsoid_geometry hd hQ hm z
  exact (counting (by omega) _ hv hs).conclusions (by omega) hv

/-- The three-dimensional conclusion for an arbitrary positive definite
quadratic form, without any spectral restriction. -/
theorem corollary_three (counting : BallSectionCardinality 3)
    {Q : QuadraticForm ℝ (Euc 3)} (hQ : Q.PosDef) (z : Euc 3) :
    StrictCount (formEllipsoid Q z) ∧ StrictEigenvalues (formEllipsoid Q z) :=
  corollary counting (by decide) hQ (middleEqual_three _) z

end Stacks.Ellipsoid
end
