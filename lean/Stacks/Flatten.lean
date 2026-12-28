-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.ShortTransverse

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Metric
open scoped ContDiff RealInnerProductSpace NNReal
namespace Stacks.Short
variable {d : ℕ} {f : Euc d → ℝ} {e x a : Euc d} {b m r : ℝ}

def correction (f : Euc d → ℝ) (e : Euc d) (b : ℝ) (x : Euc d) :=
  b⁻¹ * f x - ⟪e,x⟫

def flatten (f : Euc d → ℝ) (e : Euc d) (b : ℝ) (x : Euc d) :=
  x + correction f e b x • e

theorem flatten_side (he : ‖e‖ = 1) (hb : 0 < b) (f : Euc d → ℝ) (x : Euc d) :
    0 < ⟪e,flatten f e b x⟫ ↔ 0 < f x := by
  rw [flatten,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    he,one_pow,mul_one,correction,add_sub_cancel,mul_pos_iff_of_pos_left (inv_pos.mpr hb)]

theorem flatten_smooth (hf : ContDiff ℝ ∞ f) (e : Euc d) (b : ℝ) :
    ContDiff ℝ ∞ (flatten f e b) := by
  have ht : ContDiff ℝ ∞ (fun z => ⟪e,z⟫) := (innerSL ℝ e).contDiff
  exact contDiff_id.add (((contDiff_const.mul hf).sub ht).smul contDiff_const)

theorem flatten_close (hf : ContDiff ℝ ∞ f) (he : ‖e‖ = 1) (hb : 0 < b)
    (hh : ‖fderiv ℝ f x - b • (innerSL ℝ e)‖ ≤ b/2) :
    ‖fderiv ℝ (flatten f e b) x - ContinuousLinearMap.id ℝ (Euc d)‖ ≤ 1/2 := by
  have h₁ := (hf.differentiable (by simp) x).hasFDerivAt
  have h₂ : HasFDerivAt (correction f e b)
      (b⁻¹ • fderiv ℝ f x - innerSL ℝ e) x :=
    (h₁.const_mul _).sub (innerSL ℝ e).hasFDerivAt
  have h₃ := (hasFDerivAt_id (𝕜 := ℝ) (x := x)).add (h₂.smul_const e)
  have h₄ : fderiv ℝ (flatten f e b) x = ContinuousLinearMap.id ℝ (Euc d) +
      (b⁻¹ • fderiv ℝ f x - innerSL ℝ e).smulRight e := h₃.fderiv
  rw [h₄,add_sub_cancel_left,ContinuousLinearMap.norm_smulRight_apply,he,mul_one,
    show b⁻¹ • fderiv ℝ f x - innerSL ℝ e = b⁻¹ • (fderiv ℝ f x - b • innerSL ℝ e)
      from by rw [smul_sub,inv_smul_smul₀ hb.ne'],
    norm_smul,Real.norm_of_nonneg (inv_pos.mpr hb).le,inv_mul_le_iff₀ hb]
  linarith

theorem flatten_approx (hf : ContDiff ℝ ∞ f) (he : ‖e‖ = 1) (hb : 0 < b)
    (hh : ∀ z ∈ ball a (6*r), ‖fderiv ℝ f z - b • (innerSL ℝ e)‖ ≤ b/2) :
    ApproximatesLinearOn (flatten f e b)
      ((ContinuousLinearEquiv.refl ℝ (Euc d)) : Euc d →L[ℝ] Euc d) (ball a (6*r)) (1/2) := by
  intro x hx y hy
  have h := (convex_ball a (6*r)).norm_image_sub_le_of_norm_fderiv_le'
    (fun z _ => (flatten_smooth hf e b).differentiable (by simp) z)
    (fun z hz => flatten_close hf he hb (hh z hz)) hy hx
  simpa using h

theorem flatten_partial (hf : ContDiff ℝ ∞ f) (he : ‖e‖ = 1) (hb : 0 < b)
    (hh : ∀ z ∈ ball a (6*r), ‖fderiv ℝ f z - b • (innerSL ℝ e)‖ ≤ b/2) :
    ∃ g : OpenPartialHomeomorph (Euc d) (Euc d), ⇑g = flatten f e b ∧
      g.source = ball a (6*r) ∧
      ∀ x ∈ ball a (5*r), closedBall (g x) (r/2) ⊆ g.target := by
  have hn : Nontrivial (Euc d) := ⟨e,0,by intro h;simp [h] at he⟩
  have h := flatten_approx hf he hb hh
  have hsmall : (1/2 : ℝ≥0) <
      ‖((ContinuousLinearEquiv.refl ℝ (Euc d)).symm : Euc d →L[ℝ] Euc d)‖₊⁻¹ := by
    change (1/2 : ℝ≥0) < ‖ContinuousLinearMap.id ℝ (Euc d)‖₊⁻¹
    rw [ContinuousLinearMap.nnNorm_id]
    norm_num
  refine ⟨h.toOpenPartialHomeomorph _ _ (.inr hsmall) isOpen_ball,rfl,rfl,fun x hx => ?_⟩
  have hr : 0 ≤ r := by linarith [mem_ball.mp hx,dist_nonneg (x := x) (y := a)]
  have hs : closedBall x r ⊆ ball a (6*r) := by
    intro y hy
    exact mem_ball.mpr (by linarith [mem_ball.mp hx,mem_closedBall.mp hy,dist_triangle y x a])
  have ht := h.closedBall_subset_target (.inr hsmall) isOpen_ball hr hs
  apply Subset.trans (closedBall_subset_closedBall ?_) ht
  change r/2 ≤ ((↑(‖ContinuousLinearMap.id ℝ (Euc d)‖₊⁻¹) - ↑(1/2:ℝ≥0) : ℝ) * r)
  rw [ContinuousLinearMap.nnNorm_id,inv_one]
  push_cast
  linarith

end Stacks.Short
