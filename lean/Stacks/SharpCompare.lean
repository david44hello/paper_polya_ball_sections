-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.EdgeTail

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

namespace Stacks.Edges.Kernel

variable (K : Kernel) {b k : ℝ}

/-- The convolution of a symmetric interval with an even scaled mollifier. -/
def smooth (b k s : ℝ) := K.tail (b * (s-k)) + K.tail (b * (-s-k)) - 1

/-- A nonnegative test supported in time on the same interval as the
mollifier when its Fourier transform is smooth and compactly supported. -/
def envelope (b k s : ℝ) := K.guard (b * (s-k)) + K.guard (b * (-s-k))

theorem bound (hk : 0 ≤ k) (hb : 0 < b) (s : ℝ) :
    |(Icc (-k) k).indicator (1 : ℝ → ℝ) s - K.smooth b k s| ≤ K.envelope b k s := by
  have he : (Icc (-k) k).indicator (1 : ℝ → ℝ) s =
      step (b * (s-k)) + step (b * (-s-k)) - 1 := by
    have hm (x : ℝ) : b * x ≤ 0 ↔ x ≤ 0 := by
      simpa only [mul_zero] using (mul_le_mul_iff_right₀ hb : b * x ≤ b * 0 ↔ x ≤ 0)
    simp only [step, hm,sub_nonpos,indicator,mem_Icc,
      Pi.one_apply]
    split_ifs <;> grind
  rw [he,smooth,show ∀ a b c d : ℝ, a+b-1-(c+d-1) = (a-c)+(b-d) from by intros;ring]
  exact (abs_add_le _ _).trans (add_le_add (K.step_bound _) (K.step_bound _))

theorem envelope_nonneg (b k s : ℝ) : 0 ≤ K.envelope b k s :=
  add_nonneg (K.guard_nonneg _) (K.guard_nonneg _)

def Valid (b k : ℝ) (μ : Measure ℝ) : Prop :=
  Integrable (K.smooth b k) μ ∧ Integrable (K.envelope b k) μ

variable {K} {μ ν : Measure ℝ}

theorem desmooth (hk : 0 ≤ k) (hb : 0 < b) (h : K.Valid b k μ) :
    |μ.real (Icc (-k) k) - ∫ s, K.smooth b k s ∂μ| ≤ ∫ s, K.envelope b k s ∂μ := by
  have hi : Integrable ((Icc (-k) k).indicator (1 : ℝ → ℝ)) μ := by
    refine (h.2.add h.1.norm).mono' (aestronglyMeasurable_const.indicator measurableSet_Icc)
      (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    have ht := abs_sub_le ((Icc (-k) k).indicator (1 : ℝ → ℝ) x) (K.smooth b k x) 0
    rw [sub_zero,sub_zero] at ht
    simpa only [Pi.add_apply,Real.norm_eq_abs] using
      ht.trans (add_le_add_left (K.bound hk hb x) _)
  rw [← integral_indicator_one measurableSet_Icc,← integral_sub hi h.1]
  exact abs_integral_le_integral_abs.trans
    (integral_mono (hi.sub h.1).abs h.2 (K.bound hk hb))

/-- The two smoothed trace differences and the reference envelope mass
control the difference of sharp counts, including any endpoint atoms. -/
theorem compare (hk : 0 ≤ k) (hb : 0 < b) (hm : K.Valid b k μ) (hn : K.Valid b k ν)
    {E F B : ℝ}
    (he : |(∫ s, K.smooth b k s ∂μ) - ∫ s, K.smooth b k s ∂ν| ≤ E)
    (hf : (∫ s, K.envelope b k s ∂μ) - (∫ s, K.envelope b k s ∂ν) ≤ F)
    (hB : (∫ s, K.envelope b k s ∂ν) ≤ B) :
    |μ.real (Icc (-k) k) - ν.real (Icc (-k) k)| ≤ E + F + 2*B := by
  have h₁ := abs_le.mp (desmooth hk hb hm)
  have h₂ := abs_le.mp (desmooth hk hb hn)
  have h₃ := abs_le.mp he
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,h₃,hf,hB]

end Stacks.Edges.Kernel
