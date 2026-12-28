-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.StretchDefs

@[expose] public section

noncomputable section
namespace Stacks.Bounded

open Drum Stacks.Stretch MeasureTheory Filter Set Topology
open Classical

variable {d : ℕ}

open scoped RealInnerProductSpace

abbrev Op (d : ℕ) := Euc d →L[ℝ] Euc d

/-- The descending singular values, also for a possibly singular limit. -/
def sv (A : Op d) (i : Fin d) : ℝ := A.toLinearMap.singularValues i

theorem sv_nonneg (A : Op d) (i : Fin d) : 0 ≤ sv A i :=
  A.toLinearMap.singularValues_nonneg i

theorem sv_anti (A : Op d) : Antitone (sv A) :=
  fun _ _ h => A.toLinearMap.singularValues_antitone h

def rightBasis (A : Op d) : OrthonormalBasis (Fin d) ℝ (Euc d) :=
  A.toLinearMap.isSymmetric_adjoint_comp_self.eigenvectorBasis finrank_euclideanSpace_fin

theorem norm_sq_apply (A : Op d) (v : Euc d) :
    ‖A v‖ ^ 2 = ∑ i, sv A i ^ 2 * ⟪rightBasis A i, v⟫ ^ 2 := by
  let T := A.toLinearMap
  change ‖T v‖ ^ 2 = _
  rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_left,
    ← (rightBasis A).sum_inner_mul_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : (LinearMap.adjoint T) (T (rightBasis A i)) = sv A i ^ 2 • rightBasis A i := by
    change _ = T.singularValues i ^ 2 • _
    rw [T.sq_singularValues_fin finrank_euclideanSpace_fin i]
    exact T.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis finrank_euclideanSpace_fin i
  rw [LinearMap.adjoint_inner_left, ← LinearMap.adjoint_inner_right, he,
    real_inner_smul_right, real_inner_comm v (rightBasis A i)]
  ring

theorem lower_on_head (A : Op d) (i : Fin d) (v : Euc d)
    (h : ∀ j, i < j → ⟪rightBasis A j, v⟫ = 0) :
    sv A i * ‖v‖ ≤ ‖A v‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow, ← (rightBasis A).sum_sq_inner_right v, Finset.mul_sum, norm_sq_apply]
  refine Finset.sum_le_sum fun j _ => ?_
  rcases le_or_gt j i with hj | hj
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sv_nonneg _ _) (sv_anti A hj) 2)
      (sq_nonneg _)
  · simp [h j hj]

theorem upper_on_tail (A : Op d) (i : Fin d) (v : Euc d)
    (h : ∀ j, j < i → ⟪rightBasis A j, v⟫ = 0) :
    ‖A v‖ ≤ sv A i * ‖v‖ := by
  apply le_of_sq_le_sq _ (mul_nonneg (sv_nonneg _ _) (norm_nonneg _))
  rw [mul_pow, ← (rightBasis A).sum_sq_inner_right v, Finset.mul_sum, norm_sq_apply]
  refine Finset.sum_le_sum fun j _ => ?_
  rcases le_or_gt i j with hj | hj
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sv_nonneg _ _) (sv_anti A hj) 2)
      (sq_nonneg _)
  · simp [h j hj]

/-- A common nonzero vector in the first i+1 right singular directions of A
and the last d-i directions of B. The two sets of constraints omit entry i. -/
theorem common_vector (A B : Op d) (i : Fin d) :
    ∃ v : Euc d, v ≠ 0 ∧ sv A i * ‖v‖ ≤ ‖A v‖ ∧ ‖B v‖ ≤ sv B i * ‖v‖ := by
  let w := fun j : Fin d =>
    if i < j then rightBasis A j else if j < i then rightBasis B j else 0
  let P : Euc d →ₗ[ℝ] (Fin d → ℝ) := LinearMap.pi fun j => innerₗ (Euc d) (w j)
  have hP (v : Euc d) (j : Fin d) : P v j = ⟪w j, v⟫ := rfl
  have hn : ¬ Function.Injective P := by
    rw [LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)]
    intro h
    obtain ⟨v, hv⟩ := h (fun _ => 1)
    have hi := congrFun hv i
    simp [hP, w] at hi
  obtain ⟨v, u, hvu, hne⟩ := Function.not_injective_iff.mp hn
  have hz (j : Fin d) : ⟪w j, v - u⟫ = 0 := by rw [← hP, map_sub, hvu, sub_self]; rfl
  refine ⟨v - u, sub_ne_zero.mpr hne, lower_on_head A i _ ?_, upper_on_tail B i _ ?_⟩
  · intro j hj
    simpa only [w, ite_eq_left hj] using hz j
  · intro j hj
    simpa only [w, ite_eq_right hj.asymm, ite_eq_left hj] using hz j

theorem sv_le_add (A B : Op d) (i : Fin d) : sv A i ≤ sv B i + ‖A - B‖ := by
  obtain ⟨v, hv, ha, hb⟩ := common_vector A B i
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hv)
  rw [add_mul]
  refine ha.trans ?_
  calc
    ‖A v‖ = ‖B v + (A - B) v‖ := by
      change ‖A v‖ = ‖B v + (A v - B v)‖
      rw [add_comm, sub_add_cancel]
    _ ≤ ‖B v‖ + ‖(A - B) v‖ := norm_add_le _ _
    _ ≤ _ := add_le_add hb ((A - B).le_opNorm v)

/-- Each ordered singular value is 1-Lipschitz in the operator norm. -/
theorem sv_dist (A B : Op d) (i : Fin d) : dist (sv A i) (sv B i) ≤ dist A B := by
  rw [Real.dist_eq, dist_eq_norm, abs_sub_le_iff]
  exact ⟨sub_le_iff_le_add'.mpr (sv_le_add A B i),
    sub_le_iff_le_add'.mpr (by rw [norm_sub_rev]; exact sv_le_add B A i)⟩

theorem continuous_sv (i : Fin d) : Continuous (fun A : Op d => sv A i) :=
  (LipschitzWith.of_dist_le_mul (K := 1) (fun A B => by simpa using sv_dist A B i)).continuous

theorem sv_smul (c : ℝ) (A : Op d) (i : Fin d) : sv (c • A) i = |c| * sv A i := by
  apply le_antisymm
  · obtain ⟨v, hv, ha, hb⟩ := common_vector (c • A) A i
    apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hv)
    rw [mul_assoc]
    change _ ≤ ‖c • A v‖ at ha
    rw [norm_smul, Real.norm_eq_abs] at ha
    exact ha.trans (mul_le_mul_of_nonneg_left hb (abs_nonneg _))
  · obtain ⟨v, hv, ha, hb⟩ := common_vector A (c • A) i
    apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hv)
    rw [mul_assoc]
    change ‖c • A v‖ ≤ _ at hb
    rw [norm_smul, Real.norm_eq_abs] at hb
    exact (mul_le_mul_of_nonneg_left ha (abs_nonneg _)).trans hb

theorem opNorm_le_first (A : Op d) (hd : 0 < d) : ‖A‖ ≤ sv A ⟨0, hd⟩ :=
  A.opNorm_le_bound (sv_nonneg _ _) fun v =>
    upper_on_tail A _ v (fun j h => False.elim (Nat.not_lt_zero j.val h))

theorem injective_of_last (A : Op d) (hd : 0 < d)
    (h : 0 < sv A ⟨d - 1, by omega⟩) : Function.Injective A := by
  intro v w he
  by_contra hn
  have hl := lower_on_head A ⟨d - 1, by omega⟩ (v - w) (by
    intro j hj
    change d - 1 < j.val at hj
    omega)
  rw [map_sub, he, sub_self, norm_zero] at hl
  exact (mul_pos h (norm_pos_iff.mpr (sub_ne_zero.mpr hn))).not_ge hl
end Stacks.Bounded
end
