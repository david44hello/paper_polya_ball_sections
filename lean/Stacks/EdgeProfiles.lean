-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.EdgeLoss

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

namespace Stacks.Edges

/-- Properties of each fixed one-edge profile. Evenness is imposed
only after the profiles centered at the two edges have been added. -/
structure Profile (F : ℝ → ℝ) (R : ℝ) : Prop where
  cont : Continuous F
  limited : Limited F R
  rapid : Rapid F

namespace Band
variable (B : Band) {T b : ℝ}

theorem guard_smaller (hb : 0 < b) (ht : b ≤ T) (s : ℝ) :
    B.K.guard (T*s) ≤ B.K.guard (b*s) := by
  apply div_le_div_of_nonneg_right _ B.K.pos.le
  unfold Kernel.moment
  rw [← integral_indicator measurableSet_Ici,← integral_indicator measurableSet_Ici]
  apply integral_mono (B.K.weighted.indicator measurableSet_Ici)
    (B.K.weighted.indicator measurableSet_Ici)
  intro x
  rcases le_total 0 s with hs|hs
  · have he := mul_le_mul_of_nonneg_right ht hs
    by_cases hx : T*s ≤ x
    · rw [indicator_of_mem (show x ∈ Ici (T*s) from hx),
        indicator_of_mem (show x ∈ Ici (b*s) from he.trans hx)]
    rw [indicator_of_notMem (show x ∉ Ici (T*s) from hx)]
    by_cases hy : b*s ≤ x
    · rw [indicator_of_mem (show x ∈ Ici (b*s) from hy)]
      exact mul_nonneg ((mul_nonneg hb.le hs).trans hy) (B.K.nonneg _)
    rw [indicator_of_notMem (show x ∉ Ici (b*s) from hy)]
  · have he := mul_le_mul_of_nonpos_right ht hs
    by_cases hx : b*s ≤ x
    · rw [indicator_of_mem (show x ∈ Ici (T*s) from he.trans hx),
        indicator_of_mem (show x ∈ Ici (b*s) from hx)]
    rw [indicator_of_notMem (show x ∉ Ici (b*s) from hx)]
    by_cases hy : T*s ≤ x
    · rw [indicator_of_mem (show x ∈ Ici (T*s) from hy)]
      exact mul_nonpos_of_nonpos_of_nonneg
        ((not_le.mp hx).le.trans (mul_nonpos_of_nonneg_of_nonpos hb.le hs)) (B.K.nonneg _)
    rw [indicator_of_notMem (show x ∉ Ici (T*s) from hy)]

theorem tails_le (hb : 0 < b) (ht : b ≤ T) (s : ℝ) :
    |B.tailProfile b T s| ≤ 2 * B.guardProfile b s := by
  have he : Kernel.step (T*s) = Kernel.step (b*s) := by
    have hz {a : ℝ} (h : 0 < a) : a*s ≤ 0 ↔ s ≤ 0 := by
      simpa using (mul_le_mul_iff_right₀ h : a*s ≤ a*0 ↔ s ≤ 0)
    simp only [Kernel.step,hz hb,hz (hb.trans_le ht)]
  have hh := B.K.step_bound (T*s)
  rw [he,abs_sub_comm] at hh
  rw [two_mul]
  exact (abs_sub_le _ _ _).trans
    (add_le_add (hh.trans (B.guard_smaller hb ht _)) (B.K.step_bound _))

theorem guard_profile (hb : 0 < b) : Profile (B.guardProfile b) (B.R*b) := by
  have hc : Continuous (B.guardProfile b) := B.guard_cont.comp (continuous_const.mul continuous_id)
  refine ⟨hc,by unfold guardProfile;simpa only [abs_of_pos hb] using B.guard_limited.dilation hb.ne',fun n => ?_⟩
  have hi := ((B.major_integrable n).comp_smul hb.ne').const_mul (b⁻¹ ^ n)
  refine hi.mono' ((continuous_abs.pow _).mul hc).aestronglyMeasurable (.of_forall fun s => ?_)
  have hg := B.K.guard_nonneg (b*s)
  change ‖|s|^n * B.K.guard (b*s)‖ ≤ b⁻¹ ^ n * B.major n (b*s)
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) hg),major,← mul_assoc,← mul_pow]
  apply mul_le_mul_of_nonneg_right _ hg
  apply pow_le_pow_left₀ (by positivity)
  rw [abs_mul,abs_of_pos hb,le_inv_mul_iff₀ hb]
  linarith

theorem tail_profile (hb : 0 < b) (ht : b ≤ T) :
    Profile (B.tailProfile b T) (B.R*T) := by
  have hp := hb.trans_le ht
  have hc : Continuous (B.tailProfile b T) := by
    have := B.tail_cont
    unfold tailProfile
    fun_prop
  have hr : Rapid (B.tailProfile b T) := by
    intro n
    refine (((B.guard_profile hb).rapid n).const_mul 2).mono'
      ((continuous_abs.pow _).mul hc).aestronglyMeasurable (.of_forall fun s => ?_)
    rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_abs,mul_left_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left (B.tails_le hb ht s) (by positivity)
  have hf : Limited B.K.ρ B.R := B.outside
  have h₁ : Limited (fun s => B.K.ρ (T*s)) (B.R*T) := by
    simpa only [abs_of_pos hp] using hf.dilation hp.ne'
  have h₂ : Limited (fun s => B.K.ρ (b*s)) (B.R*T) := by
    have h' := hf.dilation hb.ne'
    rw [abs_of_pos hb] at h'
    exact fun t h => h' t ((mul_le_mul_of_nonneg_left ht B.pos.le).trans_lt h)
  have i₁ : Integrable (fun s => -T * B.K.ρ (T*s)) :=
    (B.K.integrable.comp_smul hp.ne').const_mul _
  have i₂ : Integrable (fun s => b * B.K.ρ (b*s)) :=
    (B.K.integrable.comp_smul hb.ne').const_mul _
  refine ⟨hc,?_,hr⟩
  have hi : Integrable (B.tailProfile b T) := by simpa using hr 0
  apply ((h₁.const_mul (-T)).add (h₂.const_mul b) i₁ i₂).integrate
    (mul_pos B.pos hp).le hi (i₁.add i₂)
  intro s
  have h₃ := (B.tail_deriv (T*s)).comp s ((hasDerivAt_id' s).const_mul T)
  have h₄ := (B.tail_deriv (b*s)).comp s ((hasDerivAt_id' s).const_mul b)
  convert h₃.sub h₄ using 1
  <;> first | rfl | ring

end Band
end Stacks.Edges
