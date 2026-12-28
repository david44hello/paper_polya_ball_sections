-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.BoxLinear

@[expose] public noncomputable section

open Drum Set Metric MeasureTheory Filter Topology
open scoped ContDiff

namespace Stacks.Boxes
variable {d p : ℕ} {ι : Type} [Fintype ι]

structure Squares (K : Set (Euc p)) (O : ι → Set (Euc p)) where
  ψ : ι → Euc p → ℝ
  smooth : ∀ i, ContDiff ℝ ∞ (ψ i)
  support : ∀ i, tsupport (ψ i) ⊆ O i
  unity : ∀ y ∈ K, ∑ i, (ψ i y)^2 = 1

theorem squares {K : Set (Euc p)} {O : ι → Set (Euc p)} (hc : IsClosed K)
    (ho : ∀ i, IsOpen (O i)) (hu : K ⊆ ⋃ i, O i) : Nonempty (Squares K O) := by
  classical
  obtain ⟨V,hV,hv,hs⟩ := exists_subset_iUnion_closure_subset hc ho
    (fun _ _ => Set.toFinite _) hu
  obtain ⟨W,hW,_,ht⟩ := exists_subset_iUnion_closure_subset hc hv
    (fun _ _ => Set.toFinite _) hV
  choose g hg _ he h1 using fun i =>
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) (hv i) isClosed_closure (ht i)
  let w := fun y => ∑ i, (g i y)^2
  let b := Patch.Net.correction
  let D := fun y => w y + b (w y)^2
  have hp (y : Euc p) : 0 < D y := by
    have hw : 0 ≤ w y := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rcases hw.eq_or_lt with hw | hw
    · unfold D
      rw [← hw,b.one_of_mem_closedBall (mem_closedBall_self b.rIn_pos.le)]
      norm_num
    exact add_pos_of_pos_of_nonneg hw (sq_nonneg _)
  have hw : ContDiff ℝ ∞ w := ContDiff.sum (fun i _ => (hg i).pow 2)
  have hD : ContDiff ℝ ∞ D := hw.add ((b.contDiff.comp hw).pow 2)
  refine ⟨⟨fun i y => g i y / Real.sqrt (D y), fun i =>
    (hg i).fun_div (hD.sqrt fun y => (hp y).ne') (fun y => (Real.sqrt_pos.mpr (hp y)).ne'),
      ?_,?_⟩⟩
  · intro i
    refine (closure_mono ?_).trans (hs i)
    rw [← he i]
    intro y hy hz
    exact hy (by dsimp only; rw [hz,zero_div])
  intro y hy
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hW hy)
  have hle : 1 ≤ w y := by
    have hl := Finset.single_le_sum (f := fun j => (g j y)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    rwa [(h1 i y).mp (subset_closure hi),one_pow] at hl
  have hb : b.rOut ≤ dist (w y) (0:ℝ) := by
    rw [dist_zero_right,Real.norm_of_nonneg (by linarith : 0 ≤ w y)]
    exact hle
  simp_rw [div_pow,Real.sq_sqrt (hp y).le,← Finset.sum_div]
  change w y / D y = 1
  unfold D
  rw [b.zero_of_le_dist hb,zero_pow (by decide : 2 ≠ 0),add_zero,
    div_self (zero_lt_one.trans_le hle).ne']

namespace Squares
variable {K : Set (Euc p)} {O : ι → Set (Euc p)} (Q : Squares K O)

theorem seminorm (hb : ∀ i, Bornology.IsBounded (O i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i y, ‖fderiv ℝ (Q.ψ i) y‖ ≤ C := by
  have bd (i : ι) : ∃ C : ℝ, ∀ y, ‖fderiv ℝ (Q.ψ i) y‖ ≤ C := by
    have hf := (Q.smooth i).continuous_fderiv (by simp)
    obtain ⟨R,hR⟩ := (hb i).isCompact_closure.exists_bound_of_continuousOn hf.continuousOn
    refine ⟨max 0 R,fun y => ?_⟩
    by_cases hy : y ∈ tsupport (Q.ψ i)
    · exact (hR y (subset_closure (Q.support i hy))).trans (le_max_right _ _)
    rw [fderiv_of_notMem_tsupport ℝ hy,norm_zero]
    exact le_max_left _ _
  choose C h using bd
  obtain ⟨R,hR⟩ := (Set.finite_range C).bddAbove
  exact ⟨max 0 R,le_max_left _ _,fun i y => (h i y).trans
    ((hR (mem_range_self i)).trans (le_max_right _ _))⟩

theorem gradient (π : Euc d →L[ℝ] Euc p) {C : ℝ}
    (hC : ∀ i y, ‖fderiv ℝ (Q.ψ i) y‖ ≤ C) (z : Euc d) :
    ∑ i, gradSq (Q.ψ i ∘ π) z ≤ (Fintype.card ι : ℝ) * (C * ‖π‖)^2 := by
  rw [← nsmul_eq_mul,← Finset.card_univ,← Finset.sum_const]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [grad_formula,fderiv_comp z ((Q.smooth i).differentiable (by simp) _) π.differentiableAt,
    π.fderiv]
  exact pow_le_pow_left₀ (norm_nonneg _) ((ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right (hC i _) (norm_nonneg _))) 2

end Squares
end Stacks.Boxes
