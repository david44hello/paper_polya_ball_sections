-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core

@[expose] public section

noncomputable section

namespace Stacks.Ellipsoid

open Drum MeasureTheory
open scoped RealInnerProductSpace

variable {d : ℕ}

/-- Transverse coordinates perpendicular to the slicing direction. -/
abbrev Plane (e : Euc d) := (ℝ ∙ e)ᗮ

/-- The section at height `t` in coordinates with first unit vector `e`. -/
def slice (U : Set (Euc d)) (e : Euc d) (t : ℝ) : Set (Plane e) :=
  {y | t • e + (y : Euc d) ∈ U}

/-- Empty, or a single open ball of strictly positive radius. -/
def EmptyOrBall {V : Type*} [MetricSpace V] (S : Set V) : Prop :=
  S = ∅ ∨ ∃ c : V, ∃ r : ℝ, 0 < r ∧ S = Metric.ball c r

/-- Geometric hypothesis of Theorem 1.1. -/
def BallSections (U : Set (Euc d)) : Prop :=
  ∃ e : Euc d, ‖e‖ = 1 ∧ ∀ᵐ t : ℝ, EmptyOrBall (slice U e t)

/-- The sublevel set of a translated quadratic form, with the operator taken
symmetric and positive definite in the ellipsoid theorems. -/
def ellipsoid (A : Module.End ℝ (Euc d)) (z : Euc d) : Set (Euc d) :=
  {x | ⟪A (x - z), x - z⟫ < 1}

variable {A : Module.End ℝ (Euc d)} {e : Euc d} {μ : ℝ}

/-- Project the negative linear term of the restricted quadratic onto the plane.
The displacement `w` at height `t` is `t • e - z`. -/
def sliceCenter (A : Module.End ℝ (Euc d)) (e : Euc d) (μ : ℝ) (w : Euc d) :
    Plane e :=
  (Plane e).orthogonalProjectionOnto ((-μ⁻¹) • A w)

/-- Complete the square in the transverse space. The scalar restriction
hypothesis is required only on that space, and the center can move with height. -/
theorem complete_square (hA : A.IsSymmetric) (hμ : 0 < μ)
    (hplane : ∀ y : Plane e, ⟪A y, (y : Euc d)⟫ = μ * ‖y‖ ^ 2)
    (w : Euc d) (y : Plane e) :
    ⟪A (w + y), w + (y : Euc d)⟫ =
      μ * ‖y - sliceCenter A e μ w‖ ^ 2 +
        (⟪A w, w⟫ - μ * ‖sliceCenter A e μ w‖ ^ 2) := by
  have hc : ⟪y, sliceCenter A e μ w⟫ = -μ⁻¹ * ⟪A w, (y : Euc d)⟫ := by
    rw [real_inner_comm, sliceCenter,
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right, real_inner_smul_left]
  rw [map_add, inner_add_left, inner_add_right, inner_add_right, hplane,
    hA (y : Euc d) w, real_inner_comm (A w) (y : Euc d), norm_sub_sq_real, hc]
  field_simp
  ring

/-- In particular the radius formula with a real square root covers heights
where the section is empty, since a ball of radius zero is empty. -/
theorem slice_eq_ball (hA : A.IsSymmetric) (hμ : 0 < μ)
    (hplane : ∀ y : Plane e, ⟪A y, (y : Euc d)⟫ = μ * ‖y‖ ^ 2)
    (z : Euc d) (t : ℝ) :
    let w := t • e - z
    let c := sliceCenter A e μ w
    slice (ellipsoid A z) e t = Metric.ball c (Real.sqrt
      ((1 - (⟪A w, w⟫ - μ * ‖c‖ ^ 2)) / μ)) := by
  dsimp only
  ext y
  simp only [slice, ellipsoid, Set.mem_ofPred_eq, Metric.mem_ball, dist_eq_norm]
  rw [add_sub_right_comm, complete_square hA hμ hplane, Real.lt_sqrt (norm_nonneg _),
    lt_div_iff₀ hμ, mul_comm _ μ, lt_sub_iff_add_lt]

theorem emptyOrBall_slice (hA : A.IsSymmetric) (hμ : 0 < μ)
    (hplane : ∀ y : Plane e, ⟪A y, (y : Euc d)⟫ = μ * ‖y‖ ^ 2)
    (z : Euc d) (t : ℝ) : EmptyOrBall (slice (ellipsoid A z) e t) := by
  have hball (c : Plane e) (r : ℝ) : EmptyOrBall (Metric.ball c r) := by
    rcases le_or_gt r 0 with h | h
    · exact Or.inl (Metric.ball_eq_empty.mpr h)
    · exact Or.inr ⟨c, r, h, rfl⟩
  rw [slice_eq_ball hA hμ hplane]
  exact hball _ _

end Stacks.Ellipsoid
end
