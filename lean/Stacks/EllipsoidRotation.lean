-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.EllipsoidSpectrum

@[expose] public section

noncomputable section

namespace Stacks.Ellipsoid

open Drum MeasureTheory
open scoped RealInnerProductSpace

variable {d : ℕ}

variable {A : Module.End ℝ (Euc d)}

/-- The interior entries of the increasing spectrum all equal its second
entry. Indices in Lean start at zero. -/
def MiddleEqual (hd : 3 ≤ d) (α : Fin d → ℝ) : Prop :=
  ∀ k : Fin d, 0 < k.val → k.val + 1 < d → α k = α ⟨1, by omega⟩

theorem middleEqual_three (α : Fin 3 → ℝ) : MiddleEqual (by decide) α := by
  intro k hk hk'
  apply congrArg α
  apply Fin.ext
  change k.val = 1
  omega

/-- A normal in the plane of the extreme axes. Orthogonality to this vector
balances the two exceptional terms of the quadratic form about `μ`. -/
def normal (hA : A.IsSymmetric) (i j : Fin d) (μ : ℝ) : Euc d :=
  Real.sqrt (μ - eigenvalues hA i) • axes hA i -
    Real.sqrt (eigenvalues hA j - μ) • axes hA j

/-- Normalize the normal, using the first axis when all eigenvalues coincide. -/
def direction (hA : A.IsSymmetric) (i j : Fin d) (μ : ℝ) : Euc d :=
  if normal hA i j μ = 0 then axes hA i else NormedSpace.normalize (normal hA i j μ)

theorem norm_direction (hA : A.IsSymmetric) (i j : Fin d) (μ : ℝ) :
    ‖direction hA i j μ‖ = 1 := by
  unfold direction
  split
  · exact (axes hA).norm_eq_one i
  · exact NormedSpace.norm_normalize (by assumption)

theorem normal_orthogonal (hA : A.IsSymmetric) (i j : Fin d) (μ : ℝ)
    (y : Plane (direction hA i j μ)) :
    ⟪normal hA i j μ, (y : Euc d)⟫ = 0 := by
  have hn : normal hA i j μ ∈ ℝ ∙ direction hA i j μ := by
    refine Submodule.mem_span_singleton.mpr ⟨‖normal hA i j μ‖, ?_⟩
    unfold direction
    split
    · simp [*]
    · exact NormedSpace.norm_smul_normalize _
  exact Submodule.inner_right_of_mem_orthogonal hn y.property

/-- Subtracting the scalar form leaves only the two extreme coordinates. -/
theorem two_axis_remainder (hA : A.IsSymmetric) {i j : Fin d} {μ : ℝ}
    (hij : i ≠ j) (hm : ∀ k, k ≠ i → k ≠ j → eigenvalues hA k = μ)
    (x : Euc d) :
    ⟪A x, x⟫ - μ * ‖x‖ ^ 2 =
      (eigenvalues hA j - μ) * ⟪axes hA j, x⟫ ^ 2 -
      (μ - eigenvalues hA i) * ⟪axes hA i, x⟫ ^ 2 := by
  rw [diagonal_form hA, ← (axes hA).sum_sq_inner_right, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  rw [← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset (Fin d))) (by
    intro k _ hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rw [hm k hk.1 hk.2, sub_self])]
  rw [Finset.sum_pair hij]
  ring

/-- The restriction to the whole orthogonal complement of the constructed
direction is scalar. This also covers one or both eigenvalue gaps vanishing. -/
theorem scalar_on_plane (hA : A.IsSymmetric) {i j : Fin d} {μ : ℝ}
    (hij : i ≠ j) (hi : eigenvalues hA i ≤ μ) (hj : μ ≤ eigenvalues hA j)
    (hm : ∀ k, k ≠ i → k ≠ j → eigenvalues hA k = μ)
    (y : Plane (direction hA i j μ)) :
    ⟪A y, (y : Euc d)⟫ = μ * ‖y‖ ^ 2 := by
  have h := normal_orthogonal hA i j μ y
  rw [normal, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    sub_eq_zero] at h
  have hsq := congrArg (fun r : ℝ => r ^ 2) h
  rw [mul_pow, mul_pow, Real.sq_sqrt (sub_nonneg.mpr hi),
    Real.sq_sqrt (sub_nonneg.mpr hj)] at hsq
  change ⟪A y, (y : Euc d)⟫ = μ * ‖(y : Euc d)‖ ^ 2
  rw [← sub_eq_zero, two_axis_remainder hA hij hm, sub_eq_zero]
  exact hsq.symm

/-- The fixed direction for the parallel sections of Corollary 1.2. -/
def slicingDirection (hd : 3 ≤ d) (hA : A.IsSymmetric) : Euc d :=
  direction hA ⟨0, by omega⟩ ⟨d - 1, by omega⟩ (eigenvalues hA ⟨1, by omega⟩)

theorem norm_slicingDirection (hd : 3 ≤ d) (hA : A.IsSymmetric) :
    ‖slicingDirection hd hA‖ = 1 :=
  norm_direction _ _ _ _

theorem scalar_on_slicing_plane (hd : 3 ≤ d) (hA : A.IsSymmetric)
    (hm : MiddleEqual hd (eigenvalues hA)) (y : Plane (slicingDirection hd hA)) :
    ⟪A y, (y : Euc d)⟫ = eigenvalues hA ⟨1, by omega⟩ * ‖y‖ ^ 2 := by
  let i : Fin d := ⟨0, by omega⟩
  let j : Fin d := ⟨d - 1, by omega⟩
  let m : Fin d := ⟨1, by omega⟩
  have hij : i ≠ j := by
    simp [i, j]
    omega
  have him : i ≤ m := Fin.mk_le_mk.mpr (by decide)
  have hmj : m ≤ j := Fin.mk_le_mk.mpr (by omega)
  refine scalar_on_plane hA hij (eigenvalues_mono hA him) (eigenvalues_mono hA hmj) ?_ y
  intro k hki hkj
  have h0 : k.val ≠ 0 := fun h => hki (Fin.ext h)
  have hd' : k.val ≠ d - 1 := fun h => hkj (Fin.ext h)
  exact hm k (by omega) (by omega)

/-- Every height works, including tangent and exterior heights. -/
theorem all_slices (hd : 3 ≤ d) (hA : A.IsSymmetric) (hp : PositiveDefinite A)
    (hm : MiddleEqual hd (eigenvalues hA)) (z : Euc d) (t : ℝ) :
    EmptyOrBall (slice (ellipsoid A z) (slicingDirection hd hA) t) :=
  emptyOrBall_slice hA (eigenvalues_pos hA hp _) (scalar_on_slicing_plane hd hA hm) z t

theorem ballSections_ellipsoid (hd : 3 ≤ d) (hA : A.IsSymmetric) (hp : PositiveDefinite A)
    (hm : MiddleEqual hd (eigenvalues hA)) (z : Euc d) : BallSections (ellipsoid A z) :=
  ⟨slicingDirection hd hA, norm_slicingDirection hd hA,
    Filter.Eventually.of_forall (all_slices hd hA hp hm z)⟩

theorem ballSections_three {B : Module.End ℝ (Euc 3)} (hB : B.IsSymmetric)
    (hp : PositiveDefinite B) (z : Euc 3) : BallSections (ellipsoid B z) :=
  ballSections_ellipsoid (by decide) hB hp (middleEqual_three _) z

end Stacks.Ellipsoid
end
