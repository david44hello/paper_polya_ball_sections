-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Matrix

namespace Stacks.Odd


/-! ## The two scalar substitutions in the causal kernel calculation -/

open Real

def denominator (a b t : ℝ) := a ^ 2 * (1 - t ^ 2) + b ^ 2 * t ^ 2

def angle (a b t : ℝ) := arcsin (b * t / √(denominator a b t))

def arcsineDensity (a b t : ℝ) := a * b / denominator a b t / √(1 - t ^ 2)

variable {a b t : ℝ}

theorem denominator_pos (ha : 0 < a) (hb : 0 < b) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < denominator a b t := by
  rcases ht.2.eq_or_lt with h | h
  · simp [denominator, h]
    positivity
  have : 0 < 1 - t ^ 2 := by nlinarith [ht.1]
  unfold denominator
  positivity

theorem continuousOn_angle (ha : 0 < a) (hb : 0 < b) :
    ContinuousOn (angle a b) (Icc 0 1) := by
  refine Real.continuous_arcsin.comp_continuousOn (f := fun x =>
    b * x / √(denominator a b x)) ?_
  exact ContinuousOn.div (f := fun x => b * x) (g := fun x => √(denominator a b x))
    (by fun_prop) (by unfold denominator; fun_prop)
    (fun _ hx => (Real.sqrt_pos.mpr (denominator_pos ha hb hx)).ne')

theorem hasDerivAt_angle (ha : 0 < a) (hb : 0 < b) (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (angle a b) (arcsineDensity a b t) t := by
  have hd := denominator_pos ha hb (Ioo_subset_Icc_self ht)
  have hd' := Real.sqrt_pos.mpr hd
  have ht' : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have hsq : 1 - (b * t / √(denominator a b t)) ^ 2 =
      a ^ 2 * (1 - t ^ 2) / denominator a b t := by
    rw [div_pow, Real.sq_sqrt hd.le]
    field_simp
    unfold denominator
    ring
  have hpos : 0 < 1 - (b * t / √(denominator a b t)) ^ 2 := by rw [hsq]; positivity
  have hden : HasDerivAt (denominator a b) ((b ^ 2 - a ^ 2) * 2 * t) t := by
    have h := (hasDerivAt_id' t).fun_pow 2
    convert (((h.const_sub 1).const_mul (a ^ 2)).add (h.const_mul (b ^ 2))) using 1
    · rfl
    ring
  have hz := ((hasDerivAt_id' t).const_mul b).fun_div (hden.sqrt hd.ne') hd'.ne'
  have hangle := (Real.hasDerivAt_arcsin
    (x := b * t / √(denominator a b t)) (by nlinarith) (by nlinarith)).comp t hz
  convert hangle using 1
  · rfl
  rw [hsq, Real.sqrt_div (by positivity), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ha.le]
  simp only [arcsineDensity, mul_one]
  have hs := Real.sq_sqrt hd.le
  have hs' := Real.sqrt_pos.mpr ht'
  field_simp
  rw [hs]
  unfold denominator
  ring

theorem arcsine_integral (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (arcsineDensity a b) (Ioo 0 1) ∧
      (∫ t in Ioo (0 : ℝ) 1, arcsineDensity a b t) = π / 2 := by
  have hi := intervalIntegral.integrableOn_deriv_of_nonneg (continuousOn_angle ha hb)
    (fun _ ht => hasDerivAt_angle ha hb ht) (fun t ht => by
      have := denominator_pos ha hb (Ioo_subset_Icc_self ht)
      unfold arcsineDensity
      positivity)
  refine ⟨hi.mono_set Ioo_subset_Ioc_self, ?_⟩
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      (continuousOn_angle ha hb) (fun _ ht => hasDerivAt_angle ha hb ht)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hi)]
  simp [angle, denominator, Real.sqrt_sq hb.le, hb.ne']

theorem rational_arcsine (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun t => a ^ 2 / denominator a b t / √(1 - t ^ 2)) (Ioo 0 1) ∧
    2 / π * (∫ t in Ioo (0 : ℝ) 1, a ^ 2 / denominator a b t / √(1 - t ^ 2)) = a / b := by
  have he : (fun t => a ^ 2 / denominator a b t / √(1 - t ^ 2)) =
      fun t => a / b * arcsineDensity a b t := by
    funext t
    unfold arcsineDensity
    rw [← mul_div_assoc, ← mul_div_assoc, show a / b * (a * b) = a ^ 2 by field_simp]
  rw [he, integral_const_mul, (arcsine_integral ha hb).2]
  exact ⟨(arcsine_integral ha hb).1.const_mul _, by field_simp⟩

/-- The scalar identity for positive Fourier frequency. -/
theorem frequency_identity {k : ℝ} (hk : 0 < k) :
    k / √(1 + k ^ 2) = 2 / π *
      ∫ t in Ioo (0 : ℝ) 1, k ^ 2 / (k ^ 2 + t ^ 2) / √(1 - t ^ 2) := by
  have hd : denominator k (√(1 + k ^ 2)) = fun t => k ^ 2 + t ^ 2 := by
    funext t
    rw [denominator, Real.sq_sqrt (by positivity)]
    ring
  have hh := (rational_arcsine hk (b := √(1 + k ^ 2)) (by positivity)).2
  rw [hd] at hh
  exact hh.symm

/-- The scalar rational integral in the Laplace multiplier. -/
theorem multiplier_identity {p : ℝ} (hp : 1 < p) :
    1 + 2 / π * (∫ t in Ioo (0 : ℝ) 1, t ^ 2 / (p ^ 2 - t ^ 2) / √(1 - t ^ 2)) =
      p / √(p ^ 2 - 1) := by
  have hp0 : 0 < p := by linarith
  have hs : 0 < p ^ 2 - 1 := by nlinarith
  have hd : denominator p (√(p ^ 2 - 1)) = fun t => p ^ 2 - t ^ 2 := by
    funext t
    rw [denominator, Real.sq_sqrt hs.le]
    ring
  have hd' : denominator 1 1 = fun _ => 1 := by funext t; unfold denominator; ring
  have hm := rational_arcsine hp0 (Real.sqrt_pos.mpr hs)
  have hm' := rational_arcsine zero_lt_one zero_lt_one
  rw [hd] at hm
  rw [hd'] at hm'
  have he : (∫ t in Ioo (0 : ℝ) 1, t ^ 2 / (p ^ 2 - t ^ 2) / √(1 - t ^ 2)) =
      (∫ t in Ioo (0 : ℝ) 1, p ^ 2 / (p ^ 2 - t ^ 2) / √(1 - t ^ 2)) -
      (∫ t in Ioo (0 : ℝ) 1, 1 ^ 2 / 1 / √(1 - t ^ 2)) := by
    rw [← integral_sub hm.1 hm'.1]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have hpt : 0 < p ^ 2 - t ^ 2 := by nlinarith [ht.1, ht.2]
    rw [← sub_div, show p ^ 2 / (p ^ 2 - t ^ 2) - 1 ^ 2 / 1 =
      t ^ 2 / (p ^ 2 - t ^ 2) by field_simp; ring]
  rw [he, mul_sub, hm.2, hm'.2]
  ring

end Stacks.Odd

end
