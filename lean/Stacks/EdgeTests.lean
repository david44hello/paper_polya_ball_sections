-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.EdgeBand

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

namespace Stacks.Edges

variable {b k R : ℝ} {f : ℝ → ℝ}

theorem Limited.right_edge (hf : Limited f R) (hb : 0 < b) (k : ℝ) :
    Limited (fun s => f (b*(s-k))) (R*b) := by
  simpa only [abs_of_pos hb] using (hf.dilation hb.ne').translate k

theorem Limited.left_edge (hf : Limited f R) (hb : 0 < b) (k : ℝ) :
    Limited (fun s => f (b*(-s-k))) (R*b) := by
  have he : (fun s => f (b*(-s-k))) = fun s => f ((-b)*(s-(-k))) := by
    funext s
    congr 1
    ring
  rw [he]
  simpa only [abs_neg,abs_of_pos hb] using (hf.dilation (neg_ne_zero.mpr hb.ne')).translate (-k)

/-- A test for finite propagation. R bounds time in cycles. -/
structure Test (f : ℝ → ℝ) (R : ℝ) : Prop where
  cont : Continuous f
  even : Function.Even f
  integrable : Integrable f
  limited : Limited f R

namespace Band
variable (B : Band)

theorem envelope_test (hb : 0 < b) (k : ℝ) : Test (B.K.envelope b k) (B.R*b) := by
  have hi : Integrable (fun s => B.K.guard (b*(s-k))) :=
    (B.guard_integrable.comp_smul hb.ne').comp_sub_right k
  refine ⟨?_,?_,hi.add hi.comp_neg,?_⟩
  · have := B.guard_cont
    unfold Kernel.envelope
    fun_prop
  · intro s
    simp only [Kernel.envelope,neg_neg,add_comm]
  · exact (B.guard_limited.right_edge hb k).add (B.guard_limited.left_edge hb k) hi hi.comp_neg

theorem smooth_cont (b k : ℝ) : Continuous (B.K.smooth b k) := by
  have := B.tail_cont
  unfold Kernel.smooth
  fun_prop

theorem smooth_integrable (hk : 0 ≤ k) (hb : 0 < b) : Integrable (B.K.smooth b k) := by
  have hi : Integrable ((Icc (-k) k).indicator (1 : ℝ → ℝ)) :=
    (integrableOn_const (isCompact_Icc.measure_lt_top.ne)).integrable_indicator measurableSet_Icc
  refine ((B.envelope_test hb k).integrable.add hi.norm).mono'
    (B.smooth_cont _ _).aestronglyMeasurable (.of_forall fun s => ?_)
  have ht := abs_sub_le (B.K.smooth b k s) ((Icc (-k) k).indicator (1 : ℝ → ℝ) s) 0
  rw [sub_zero,sub_zero,abs_sub_comm] at ht
  simpa only [Pi.add_apply,Real.norm_eq_abs] using ht.trans (add_le_add_left (B.K.bound hk hb s) _)

theorem smooth_deriv (b k s : ℝ) : HasDerivAt (B.K.smooth b k)
    (-b * B.K.ρ (b*(s-k)) + b * B.K.ρ (b*(-s-k))) s := by
  have h₁ := (B.tail_deriv (b*(s-k))).comp s (((hasDerivAt_id' s).sub_const k).const_mul b)
  have h₂ := (B.tail_deriv (b*(-s-k))).comp s (((hasDerivAt_id' s).neg.sub_const k).const_mul b)
  convert (h₁.add h₂).sub_const 1 using 1
  · rfl
  ring

theorem smooth_test (hk : 0 ≤ k) (hb : 0 < b) : Test (B.K.smooth b k) (B.R*b) := by
  have hi : Integrable (fun s => B.K.ρ (b*(s-k))) :=
    (B.K.integrable.comp_smul hb.ne').comp_sub_right k
  have hr : Limited B.K.ρ B.R := B.outside
  have hm := ((hr.right_edge hb k).const_mul (-b)).add ((hr.left_edge hb k).const_mul b)
    (hi.const_mul _) (hi.comp_neg.const_mul _)
  have hj := (hi.const_mul (-b)).add (hi.comp_neg.const_mul b)
  have hv := B.smooth_integrable hk hb
  refine ⟨B.smooth_cont _ _,?_,hv,
    hm.integrate (mul_pos B.pos hb).le hv hj (B.smooth_deriv b k)⟩
  intro s
  simp only [Kernel.smooth,neg_neg,add_comm]

end Band
end Stacks.Edges
