-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.EllipsoidSections

@[expose] public section

noncomputable section

namespace Stacks.Ellipsoid

open Drum MeasureTheory
open scoped RealInnerProductSpace

variable {d : ℕ}

variable {A : Module.End ℝ (Euc d)}

/-- Strict positivity of the quadratic form. Symmetry of the representing
operator is supplied separately. -/
def PositiveDefinite (A : Module.End ℝ (Euc d)) : Prop :=
  ∀ x, x ≠ 0 → 0 < ⟪A x, x⟫

/-- Eigenvalues with multiplicity in increasing order. Mathlib numbers them
from largest to smallest, so we reverse the index. -/
def eigenvalues (hA : A.IsSymmetric) (i : Fin d) : ℝ :=
  hA.eigenvalues finrank_euclideanSpace_fin i.rev

/-- Orthonormal principal axes indexed in the same order as `eigenvalues`. -/
def axes (hA : A.IsSymmetric) : OrthonormalBasis (Fin d) ℝ (Euc d) :=
  (hA.eigenvectorBasis finrank_euclideanSpace_fin).reindex Fin.revPerm

theorem eigenvalues_mono (hA : A.IsSymmetric) : Monotone (eigenvalues hA) :=
  (hA.eigenvalues_antitone finrank_euclideanSpace_fin).comp Fin.rev_anti

theorem apply_axes (hA : A.IsSymmetric) (i : Fin d) :
    A (axes hA i) = eigenvalues hA i • axes hA i := by
  simp [axes, eigenvalues, OrthonormalBasis.reindex_apply]

theorem eigenvalues_pos (hA : A.IsSymmetric) (hp : PositiveDefinite A) (i : Fin d) :
    0 < eigenvalues hA i := by
  have h := hp (axes hA i) ((axes hA).orthonormal.ne_zero i)
  simpa [apply_axes, real_inner_smul_left, real_inner_self_eq_norm_sq] using h

/-- The defining quadratic in orthonormal eigen-coordinates. -/
theorem diagonal_form (hA : A.IsSymmetric) (x : Euc d) :
    ⟪A x, x⟫ = ∑ i, eigenvalues hA i * ⟪axes hA i, x⟫ ^ 2 := by
  rw [← (axes hA).sum_inner_mul_inner (A x) x]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hA x, apply_axes, real_inner_smul_right, real_inner_comm (axes hA i) x,
    pow_two, mul_assoc]

/-- Compare with the ball determined by the smallest eigenvalue. -/
theorem ellipsoid_subset_ball (hA : A.IsSymmetric) (hp : PositiveDefinite A)
    (hd : 0 < d) (z : Euc d) :
    ellipsoid A z ⊆ Metric.ball z (Real.sqrt (1 / eigenvalues hA ⟨0, hd⟩)) := by
  intro x hx
  change ⟪A (x - z), x - z⟫ < 1 at hx
  rw [Metric.mem_ball, dist_eq_norm, Real.lt_sqrt (norm_nonneg _),
    lt_div_iff₀ (eigenvalues_pos hA hp _), mul_comm]
  refine lt_of_le_of_lt ?_ hx
  rw [diagonal_form hA, ← (axes hA).sum_sq_inner_right, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (eigenvalues_mono hA (show (⟨0, hd⟩ : Fin d) ≤ i from
      Fin.mk_le_mk.mpr (Nat.zero_le _))) (sq_nonneg _)

theorem finiteVolOpen_ellipsoid (hA : A.IsSymmetric) (hp : PositiveDefinite A)
    (hd : 0 < d) (z : Euc d) : IsFiniteVolOpen (ellipsoid A z) := by
  have ho : IsOpen (ellipsoid A z) := by
    have hc : Continuous (fun x : Euc d => x - z) := continuous_id.sub continuous_const
    exact isOpen_lt ((hA.continuous.comp hc).inner hc) continuous_const
  refine ⟨ho, ho.measure_pos _ ⟨z, ?_⟩, ?_⟩
  · simp [ellipsoid]
  · exact lt_of_le_of_lt (measure_mono (ellipsoid_subset_ball hA hp hd z))
      measure_ball_lt_top

end Stacks.Ellipsoid
end
