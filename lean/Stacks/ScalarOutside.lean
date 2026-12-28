-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.ScalarInside

@[expose] public section

noncomputable section

open Real MeasureTheory Set

namespace Stacks.Scalar

def outside (x t : ℝ) : ℝ := (x-t)*(2-x+t) / √(2*t+t^2)

/-- Restrict to the translated support, then put t = -1-p. -/
theorem Iplus_eq {x : ℝ} (hx : 0 ≤ x) :
    Iplus x = ∫ t in (max 0 (x-2))..x, outside x t := by
  let a := max 0 (x-2)
  have ha : a ≤ x := max_le hx (by linarith)
  have ha₀ : 0 ≤ a := le_max_left _ _
  have ha₂ : x-2 ≤ a := le_max_right _ _
  have hb : -1-x ≤ -1-a := by linarith
  have hi : Iplus x = ∫ p in (-1-x)..(-1-a), kernel x p := by
    rw [intervalIntegral.integral_of_le hb, integral_Ioc_eq_integral_Ioo]
    unfold Iplus
    rw [← integral_indicator (measurableSet_lt measurable_const (by fun_prop)),
      ← integral_indicator measurableSet_Ioo]
    apply integral_congr_ae
    filter_upwards with p
    by_cases hp : p ∈ Ioo (-1-x) (-1-a)
    · have h : 1 < |p| := lt_abs.mpr (Or.inr (by linarith [hp.2]))
      rw [indicator_of_mem (show p ∈ {p : ℝ | 1 < |p|} from h), indicator_of_mem hp]
    rw [indicator_of_notMem hp]
    by_cases h : p ∈ {p : ℝ | 1 < |p|}
    · rw [indicator_of_mem h]
      have hf : f p = 0 ∧ f (p+x) = 0 := by
        change 1 < |p| at h
        rcases lt_abs.mp h with h' | h'
        · exact ⟨f_right h'.le, f_right (by linarith)⟩
        refine ⟨f_left (by linarith), ?_⟩
        by_cases hq : p+x ≤ -1
        · exact f_left hq
        apply f_right
        by_contra! hq'
        apply hp
        exact ⟨by linarith, lt_sub_comm.mpr (max_lt (by linarith) (by linarith))⟩
      simp [kernel, hf.1, hf.2]
    · rw [indicator_of_notMem h]
  rw [hi, ← intervalIntegral.integral_comp_sub_left (a := a) (b := x) (kernel x) (-1)]
  apply intervalIntegral.integral_congr_Ioo_of_le ha
  intro t ht
  have ht₀ := ha₀.trans_lt ht.1
  have hq : -1-t+x ∈ Ioo (-1:ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  dsimp only [kernel, outside]
  rw [f_left (show -1-t ≤ -1 by linarith), sub_zero, f_sq hq,
    abs_of_neg (show 1-(-1-t)^2 < 0 by nlinarith)]
  congr 1
  · ring
  · congr 1
    ring

/-- Pointwise replacement of (1+t/2)^(-1/2) by its rounded chord. -/
theorem chord_bound {t : ℝ} (ht : 0 < t) (ht' : t ≤ 2) :
    √2 * √t ≤ (1 - 0.146*t)*√(2*t+t^2) := by
  have h : 0 ≤ 1 - 0.146*t := by linarith
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, sq_sqrt (by norm_num : (0:ℝ) ≤ 2), sq_sqrt ht.le,
    sq_sqrt (by positivity)]
  have hp : 0 ≤ 0.208 - 0.124684*t + 0.010658*t^2 := by
    nlinarith [sq_nonneg (t-2)]
  nlinarith only [mul_nonneg (sq_nonneg t) hp]

def upper (x t : ℝ) : ℝ :=
  (x-t)*(2-x+t)*(1 - 0.146*t) / (√2 * √t)

theorem outside_le {x t : ℝ} (hx : x ≤ 2) (ht : t ∈ Ioo (0:ℝ) x) :
    0 ≤ outside x t ∧ outside x t ≤ upper x t := by
  have ht₀ := ht.1
  have hm : 0 ≤ (x-t)*(2-x+t) := mul_nonneg (by linarith [ht.2]) (by linarith)
  unfold outside upper
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left (chord_bound ht₀ (ht.2.le.trans hx)) hm]

def cubicInt (a b c d t : ℝ) : ℝ :=
  2 * √t * (a + b*t/3 + c*t^2/5 + d*t^3/7) / √2

theorem cubicInt_deriv (a b c d : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (cubicInt a b c d) ((a + b*t + c*t^2 + d*t^3)/(√2 * √t)) t := by
  have h := hasDerivAt_id' t
  have hp : HasDerivAt (fun u => a + b*u/3 + c*u^2/5 + d*u^3/7)
      (b/3 + 2*c*t/5 + 3*d*t^2/7) t := by
    convert (((((h.const_mul b).div_const 3).const_add a).add
      (((h.pow 2).const_mul c).div_const 5)).add
      (((h.pow 3).const_mul d).div_const 7)) using 1
    ring
  unfold cubicInt
  convert (((h.sqrt ht.ne').const_mul 2).mul hp).div_const (√2) using 1
  field_simp
  rw [sq_sqrt ht.le]
  ring

def upperInt (x : ℝ) : ℝ → ℝ :=
  cubicInt (x*(2-x)) (2*x-2-0.146*x*(2-x)) (-1-0.146*(2*x-2)) 0.146

theorem upper_deriv (x : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (upperInt x) (upper x t) t := by
  unfold upperInt upper
  convert cubicInt_deriv _ _ _ _ ht using 1
  ring

theorem upper_continuous (x : ℝ) : Continuous (upperInt x) := by
  unfold upperInt cubicInt
  fun_prop

def factor (x : ℝ) : ℝ := 1 - 2*x/5 - 0.146*(x/5 - 2*x^2/35)

theorem upper_eval {x : ℝ} (hx : 0 ≤ x) :
    upperInt x x - upperInt x 0 = (4*√2/3)*(√x)^3 * factor x := by
  unfold upperInt cubicInt factor
  rw [sqrt_zero, pow_succ (√x) 2, sq_sqrt hx]
  field_simp
  rw [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

theorem dominated_interval {f g : ℝ → ℝ} {x : ℝ} (hx : 0 ≤ x)
    (hg : IntervalIntegrable g volume 0 x) (hf : Measurable f)
    (h : ∀ t ∈ Ioo (0:ℝ) x, 0 ≤ f t ∧ f t ≤ g t) :
    IntervalIntegrable f volume 0 x ∧ (∫ t in (0:ℝ)..x, f t) ≤ ∫ t in (0:ℝ)..x, g t := by
  have hi : IntervalIntegrable f volume 0 x := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hx] at hg ⊢
    apply Integrable.mono' hg hf.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (h t ht).1]
    exact (h t ht).2
  exact ⟨hi, intervalIntegral.integral_mono_on_of_le_Ioo hx hi hg (fun t ht => (h t ht).2)⟩

theorem outside_bound {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 2) :
    IntervalIntegrable (outside x) volume 0 x ∧
      Iplus x ≤ (4*√2/3)*(√x)^3 * factor x := by
  have hd : ∀ t ∈ Ioo (0:ℝ) x, HasDerivAt (upperInt x) (upper x t) t :=
    fun _ ht => upper_deriv x ht.1
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).2
    (intervalIntegral.integrableOn_deriv_of_nonneg (upper_continuous x).continuousOn hd
      (fun _ ht => (outside_le hx' ht).1.trans (outside_le hx' ht).2))
  rw [Iplus_eq hx, max_eq_left (by linarith : x-2 ≤ 0), ← upper_eval hx,
    ← intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx
      (upper_continuous x).continuousOn hd hi]
  exact dominated_interval hx hi (by unfold outside; fun_prop) (fun _ ht => outside_le hx' ht)

theorem outside_decreases {x : ℝ} (hx : 2 ≤ x) : Iplus x ≤ Iplus 2 := by
  have h : Iplus x = ∫ t in (0:ℝ)..2, outside x (t+(x-2)) := by
    rw [Iplus_eq (by linarith : 0 ≤ x), max_eq_right (by linarith : 0 ≤ x-2),
      intervalIntegral.integral_comp_add_right, zero_add, show 2+(x-2) = x by ring]
  rw [h, Iplus_eq (by norm_num : (0:ℝ) ≤ 2), sub_self, max_self]
  refine (dominated_interval (by norm_num : (0:ℝ) ≤ 2)
    (outside_bound (by norm_num : (0:ℝ) ≤ 2) le_rfl).1
    (by unfold outside; fun_prop) ?_).2
  intro t ht
  have ht₀ := ht.1
  have ht' : t ≤ t+(x-2) := by linarith
  have hp := ht₀.trans_le ht'
  unfold outside
  rw [show x-(t+(x-2)) = 2-t by ring, show 2-x+(t+(x-2)) = t by ring, sub_self, zero_add]
  have hn := sub_nonneg.mpr ht.2.le
  refine ⟨by positivity, ?_⟩
  gcongr

end Stacks.Scalar

