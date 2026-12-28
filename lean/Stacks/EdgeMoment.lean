-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.EdgeWeight
public import Stacks.Mollifier

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open scoped ENNReal

namespace Stacks.Edges

theorem nonempty_band : Nonempty Band := by
  obtain ⟨K,R,hR,hc,he,hi,hf⟩ := mollifier
  exact ⟨K,R,hR,hc,he,hi,hf⟩

def Rapid (f : ℝ → ℝ) : Prop := ∀ n : ℕ, Integrable (fun s => |s|^n * f s)

namespace Band
variable (B : Band) {k b : ℝ}

theorem envelope_power (hk : 0 < k) (hb : 0 < b) (hl : 1 ≤ b*k) (n : ℕ) :
    Integrable (fun s => |s|^n * B.K.envelope b k s) ∧
    (∫ s, |s|^n * B.K.envelope b k s) ≤ 2 * (k^n / b) * B.weight n := by
  let w := fun s : ℝ => |s|^n
  have hm : Measurable w := by unfold w; fun_prop
  have hp (s) : 0 ≤ w s := by unfold w; positivity
  have ht : ∀ᵐ s : ℝ, ENNReal.ofReal (w s) < ⊤ := .of_forall fun _ => ENNReal.ofReal_lt_top
  have h := B.envelope_weight hb hm hp
    (surround (n := n) hk hb hl zero_le_one (fun _ => (one_mul _).symm.le))
  unfold density at h
  rw [integrable_withDensity_iff_integrable_smul' hm.ennreal_ofReal ht,
    integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal ht] at h
  simpa only [smul_eq_mul,fun s => ENNReal.toReal_ofReal (hp s),one_mul] using h

theorem rapid_smooth (hk : 0 < k) (hb : 0 < b) (hl : 1 ≤ b*k) :
    Rapid (B.K.smooth b k) := by
  intro n
  let f := fun s : ℝ => |s|^n
  let V := Icc (-k) k
  have hc : Continuous f := continuous_abs.pow _
  have hi : Integrable (V.indicator f) :=
    (hc.integrableOn_Icc).integrable_indicator measurableSet_Icc
  refine ((B.envelope_power hk hb hl n).1.add hi.norm).mono'
    (hc.mul (B.smooth_cont _ _)).aestronglyMeasurable (.of_forall fun s => ?_)
  have ht := abs_sub_le (B.K.smooth b k s) (V.indicator (1 : ℝ → ℝ) s) 0
  rw [sub_zero,sub_zero,abs_sub_comm] at ht
  have hh := mul_le_mul_of_nonneg_left (ht.trans (add_le_add_left (B.K.bound hk.le hb s) _))
    (pow_nonneg (abs_nonneg s) n)
  rw [mul_add] at hh
  simp only [Pi.add_apply,Real.norm_eq_abs,abs_mul,abs_pow,abs_abs]
  by_cases hs : s ∈ V
  · simpa only [f,indicator_of_mem hs,Pi.one_apply,abs_one,mul_one,abs_pow,abs_abs] using hh
  · simpa only [indicator_of_notMem hs,abs_zero,mul_zero] using hh

theorem rapid_envelope (hk : 0 < k) (hb : 0 < b) (hl : 1 ≤ b*k) :
    Rapid (B.K.envelope b k) := fun n => (B.envelope_power hk hb hl n).1

end Band
end Stacks.Edges
