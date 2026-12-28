-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Drum.Analysis

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

namespace Stacks.Edges

/-- A centered nonnegative mollifier. No smoothness or evenness is needed
for the order estimates. The positive first moment fixes the scale. -/
structure Kernel where
  ρ : ℝ → ℝ
  nonneg : ∀ x, 0 ≤ ρ x
  integrable : Integrable ρ
  mass : (∫ x, ρ x) = 1
  weighted : Integrable (fun x => x * ρ x)
  centered : (∫ x, x * ρ x) = 0
  pos : 0 < ∫ x in Ici (0 : ℝ), x * ρ x

namespace Kernel
variable (K : Kernel)

def mean := ∫ x in Ici (0 : ℝ), x * K.ρ x
def tail (s : ℝ) := ∫ x in Ici s, K.ρ x
def moment (s : ℝ) := ∫ x in Ici s, x * K.ρ x
def guard (s : ℝ) := K.moment s / K.mean

theorem upper (s : ℝ) : K.tail s ≤ 1 :=
  (setIntegral_le_integral K.integrable (.of_forall K.nonneg)).trans_eq K.mass

theorem lower (s : ℝ) : 0 ≤ K.tail s :=
  integral_nonneg K.nonneg

theorem right (s : ℝ) (hs : 0 ≤ s) : K.mean * K.tail s ≤ K.moment s := by
  let f := fun x => x * K.ρ x - K.mean * K.ρ x
  have hi : Integrable f := K.weighted.sub (K.integrable.const_mul _)
  have he (a : ℝ) : (∫ x in Ici a, f x) = K.moment a - K.mean * K.tail a := by
    unfold f moment tail
    rw [integral_sub K.weighted.integrableOn (K.integrable.const_mul _).integrableOn,
      integral_const_mul]
  rw [← sub_nonneg,← he]
  rcases le_total K.mean s with h|h
  · exact setIntegral_nonneg measurableSet_Ici fun x hx =>
      sub_nonneg.mpr (mul_le_mul_of_nonneg_right (h.trans hx) (K.nonneg _))
  have hz : 0 ≤ ∫ x in Ici (0 : ℝ), f x := by
    rw [he]
    exact sub_nonneg.mpr (mul_le_of_le_one_right K.pos.le (K.upper 0))
  apply hz.trans
  rw [← integral_indicator measurableSet_Ici,← integral_indicator measurableSet_Ici]
  apply integral_mono (hi.indicator measurableSet_Ici) (hi.indicator measurableSet_Ici)
  intro x
  by_cases hx : s ≤ x
  · simp only [indicator_of_mem (show x ∈ Ici s from hx),
      indicator_of_mem (show x ∈ Ici (0 : ℝ) from hs.trans hx),le_refl]
  rw [indicator_of_notMem (show x ∉ Ici s from hx)]
  by_cases hy : 0 ≤ x
  · rw [indicator_of_mem (show x ∈ Ici (0 : ℝ) from hy)]
    exact sub_nonpos.mpr (mul_le_mul_of_nonneg_right ((not_le.mp hx).le.trans h) (K.nonneg _))
  rw [indicator_of_notMem (show x ∉ Ici (0 : ℝ) from hy)]

theorem left (s : ℝ) (hs : s ≤ 0) : K.mean * (1 - K.tail s) ≤ K.moment s := by
  let f := fun x => -(x * K.ρ x) - K.mean * K.ρ x
  have hi : Integrable f := K.weighted.neg.sub (K.integrable.const_mul _)
  have he (a : ℝ) : (∫ x in Iio a, f x) = K.moment a - K.mean * (1 - K.tail a) := by
    unfold f moment tail
    rw [integral_sub (show IntegrableOn (fun x => -(x * K.ρ x)) (Iio a) volume from K.weighted.neg.integrableOn)
       (K.integrable.const_mul _).integrableOn,
      integral_neg,integral_const_mul,← compl_Ici,setIntegral_compl measurableSet_Ici K.weighted,
      setIntegral_compl measurableSet_Ici K.integrable,K.centered,K.mass,zero_sub,neg_neg]
  rw [← sub_nonneg,← he]
  rcases le_total s (-K.mean) with h|h
  · apply setIntegral_nonneg measurableSet_Iio
    intro x hx
    change x < s at hx
    unfold f
    rw [← neg_mul]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right (by linarith) (K.nonneg _))
  have hz : 0 ≤ ∫ x in Iio (0 : ℝ), f x := by
    rw [he]
    exact sub_nonneg.mpr (mul_le_of_le_one_right K.pos.le (sub_le_self _ (K.lower 0)))
  apply hz.trans
  rw [← integral_indicator measurableSet_Iio,← integral_indicator measurableSet_Iio]
  apply integral_mono (hi.indicator measurableSet_Iio) (hi.indicator measurableSet_Iio)
  intro x
  by_cases hx : x < s
  · simp only [indicator_of_mem (show x ∈ Iio s from hx),
      indicator_of_mem (show x ∈ Iio (0 : ℝ) from hx.trans_le hs),le_refl]
  rw [indicator_of_notMem (show x ∉ Iio s from hx)]
  by_cases hy : x < 0
  · rw [indicator_of_mem (show x ∈ Iio (0 : ℝ) from hy)]
    unfold f
    rw [← neg_mul]
    exact sub_nonpos.mpr (mul_le_mul_of_nonneg_right (by linarith) (K.nonneg _))
  rw [indicator_of_notMem (show x ∉ Iio (0 : ℝ) from hy)]

def step (s : ℝ) : ℝ := if s ≤ 0 then 1 else 0

theorem step_bound (s : ℝ) : |step s - K.tail s| ≤ K.guard s := by
  rw [guard,le_div_iff₀ (show 0 < K.mean from K.pos),mul_comm]
  by_cases hs : s ≤ 0
  · rw [step,ite_eq_left hs,abs_of_nonneg (sub_nonneg.mpr (K.upper s))]
    exact K.left s hs
  rw [step,ite_eq_right hs,zero_sub,abs_neg,abs_of_nonneg (K.lower s)]
  exact K.right s (not_le.mp hs).le

theorem guard_nonneg (s : ℝ) : 0 ≤ K.guard s := (abs_nonneg _).trans (K.step_bound s)

end Kernel
end Stacks.Edges
