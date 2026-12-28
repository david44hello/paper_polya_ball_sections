-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.HeightProjection

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Metric
open scoped ContDiff RealInnerProductSpace NNReal
namespace Stacks.Short
variable {d : ℕ} {f : Euc d → ℝ} {e x a : Euc d} {b m r : ℝ}


theorem height_sign {g : OpenPartialHomeomorph (Euc d) (Euc d)}
    (he : ‖e‖ = 1) (hs : g.source = ball a (6*r)) (gc : ContDiff ℝ ∞ g)
    (hd : ∀ x, dropAxis e (g x) = dropAxis e x)
    (hclose : ∀ x ∈ g.source, ‖fderiv ℝ g x - ContinuousLinearMap.id ℝ (Euc d)‖ ≤ 1/2)
    (hx : x ∈ g.source) (ht : dropAxis e x ∈ g.target) :
    0 < ⟪e,g x⟫ ↔ ⟪e,g.symm (dropAxis e x)⟫ < ⟪e,x⟫ := by
  let y := g.symm (dropAxis e x)
  have hy : y ∈ g.source := g.map_target ht
  have hy' : g y = dropAxis e x := g.right_inv ht
  have hdrop : dropAxis e y = dropAxis e x := by rw [← hd y,hy',drop_idem he]
  let t := ⟪e,x⟫ - ⟪e,y⟫
  have hx' : x-y = t • e := by
    unfold dropAxis at hdrop
    unfold t
    rw [sub_smul]
    have ht := sub_eq_iff_eq_add.mp hdrop
    conv_lhs => rhs; rw [ht]
    abel
  have hconv : Convex ℝ g.source := by rw [hs]; exact convex_ball _ _
  have hm := hconv.norm_image_sub_le_of_norm_fderiv_le'
    (fun z _ => gc.differentiable (by simp) z) hclose hy hx
  have h₁ := (abs_real_inner_le_norm e _).trans (mul_le_mul_of_nonneg_left hm (norm_nonneg _))
  rw [he,one_mul,inner_sub_right,inner_sub_right,hy',drop_normal he,
    ContinuousLinearMap.id_apply,hx',real_inner_smul_right,real_inner_self_eq_norm_sq,
    he,one_pow,mul_one,norm_smul,he,mul_one,Real.norm_eq_abs,sub_zero] at h₁
  change 0 < _ ↔ ⟪e,y⟫ < _
  conv_rhs => rw [← sub_pos]
  change (0 : ℝ) < ⟪e,g x⟫ ↔ 0 < t
  constructor
  · intro hh
    by_contra! hn
    rw [abs_of_nonpos hn] at h₁
    linarith [(abs_le.mp h₁).2]
  · intro hp
    rw [abs_of_pos hp] at h₁
    linarith [(abs_le.mp h₁).1]

end Stacks.Short
