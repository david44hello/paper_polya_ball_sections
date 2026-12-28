-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.Moment

@[expose] public section
noncomputable section

open MeasureTheory Real Set
open scoped ENNReal

namespace Stacks.Moment

open ProbabilityTheory

/-- The second parameter of the beta law is half the dimension of the
ball perpendicular to the chord. -/
def chordShape (q : ℕ) : ℝ := ((q : ℝ) - 2) / 2

/-- Push the beta law on squared half-lengths forward by the square root.
For the zero-dimensional perpendicular ball there is just one chord. -/
def chordLaw (q : ℕ) : Measure ℝ :=
  if 2 < q then (betaMeasure 2 (chordShape q)).map Real.sqrt else Measure.dirac 1

variable {q : ℕ}

theorem chordShape_pos (hq : 2 < q) : 0 < chordShape q :=
  half_pos (sub_pos.mpr (by exact_mod_cast hq))

theorem chordLaw_two : chordLaw 2 = Measure.dirac 1 := by simp [chordLaw]

theorem chordLaw_eq (hq : 2 < q) :
    chordLaw q = (betaMeasure 2 (chordShape q)).map Real.sqrt :=
  ite_eq_left hq

instance chordLaw_probability (q : ℕ) : IsProbabilityMeasure (chordLaw q) where
  measure_univ := by
    by_cases hq : 2 < q
    · let _ := isProbabilityMeasureBeta (by norm_num : (0 : ℝ) < 2) (chordShape_pos hq)
      rw [chordLaw_eq hq, Measure.map_apply Real.continuous_sqrt.measurable
        MeasurableSet.univ, preimage_univ, measure_univ]
    · simp [chordLaw, hq]

theorem chordLaw_mass (q : ℕ) : (chordLaw q).real univ = 1 := by simp

theorem beta_ae (a b : ℝ) : ∀ᵐ x ∂betaMeasure a b, 0 < x ∧ x < 1 := by
  have hm : Measurable (betaPDF a b) := (measurable_betaPDFReal a b).ennreal_ofReal
  rw [betaMeasure, ae_withDensity_iff hm]
  refine Filter.Eventually.of_forall fun x hx => ?_
  by_contra he
  exact hx (by simp [betaPDF, betaPDFReal, he])

/-- Squaring the random half-length recovers the beta distribution exactly. -/
theorem chordLaw_sq (hq : 2 < q) :
    (chordLaw q).map (fun h => h^2) = betaMeasure 2 (chordShape q) := by
  rw [chordLaw_eq hq, Measure.map_map (by fun_prop) Real.continuous_sqrt.measurable]
  refine (Measure.map_congr ?_).trans Measure.map_id
  filter_upwards [beta_ae 2 (chordShape q)] with x hx
  exact Real.sq_sqrt hx.1.le

theorem chordLaw_ae_lt (hq : 2 < q) :
    ∀ᵐ h ∂chordLaw q, 0 < h ∧ h < 1 := by
  rw [chordLaw_eq hq, ae_map_iff Real.continuous_sqrt.measurable.aemeasurable measurableSet_Ioo]
  filter_upwards [beta_ae 2 (chordShape q)] with x hx
  exact ⟨Real.sqrt_pos.mpr hx.1, (Real.sqrt_lt hx.1.le zero_le_one).mpr (by simpa using hx.2)⟩

theorem chordLaw_ae (q : ℕ) : ∀ᵐ h ∂chordLaw q, 0 < h ∧ h ≤ 1 := by
  by_cases hq : 2 < q
  · exact (chordLaw_ae_lt hq).mono fun _ hx => ⟨hx.1, hx.2.le⟩
  · rw [chordLaw, ite_eq_right hq, ae_dirac_eq]
    norm_num

theorem chordLaw_ae_pos (q : ℕ) : ∀ᵐ h ∂chordLaw q, 0 < h :=
  (chordLaw_ae q).mono fun _ hh => hh.1

theorem chordLaw_support (q : ℕ) : (chordLaw q).support ⊆ Icc 0 1 :=
  Measure.support_subset_of_isClosed isClosed_Icc
    ((chordLaw_ae q).mono fun _ hh => ⟨hh.1.le, hh.2⟩)

/-- A formula over the open unit interval, useful also for radial integration. -/
theorem beta_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (f : ℝ → ℝ) :
    (∫ x, f x ∂betaMeasure a b) =
      (1 / beta a b) * ∫ x in Ioo (0 : ℝ) 1, x^(a-1) * (1-x)^(b-1) * f x := by
  have hm : Measurable (betaPDF a b) := (measurable_betaPDFReal a b).ennreal_ofReal
  have hf : ∀ᵐ x ∂(volume : Measure ℝ), betaPDF a b x < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [betaMeasure, integral_withDensity_eq_integral_toReal_smul hm hf,
    ← integral_indicator measurableSet_Ioo, ← integral_const_mul]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  dsimp only
  by_cases hx : x ∈ Ioo (0 : ℝ) 1
  · have h := betaPDFReal_pos hx.1 hx.2 ha hb
    rw [indicator_of_mem hx, betaPDF, ENNReal.toReal_ofReal h.le, smul_eq_mul,
      betaPDFReal, ite_eq_left (show 0 < x ∧ x < 1 from hx)]
    ring
  · simp [betaPDF, betaPDFReal, show ¬ (0 < x ∧ x < 1) from hx]

theorem beta_value {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ x in Ioo (0 : ℝ) 1, x^(a-1) * (1-x)^(b-1)) = beta a b := by
  let _ := isProbabilityMeasureBeta ha hb
  have h := beta_integral ha hb (fun _ => 1)
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one, one_div] at h
  rw [← div_eq_inv_mul] at h
  exact (div_eq_one_iff_eq (beta_pos ha hb).ne').mp h.symm

theorem chordLaw_integral (hq : 2 < q) {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ h, f h ∂chordLaw q) =
      (1 / beta 2 (chordShape q)) *
        ∫ x in Ioo (0 : ℝ) 1, x * (1-x)^(chordShape q-1) * f (√x) := by
  rw [chordLaw_eq hq, integral_map Real.continuous_sqrt.measurable.aemeasurable
    hf.aestronglyMeasurable, beta_integral (by norm_num) (chordShape_pos hq)]
  norm_num

theorem beta_ratio (hq : 2 < q) (j : ℝ) :
    (1 / beta 2 (chordShape q)) * beta (2-j) (chordShape q) = chord q j := by
  have ht := chordShape_pos hq
  have hg := Real.Gamma_pos_of_pos ht
  have hq' : 2 + chordShape q = 1 + (q : ℝ) / 2 := by unfold chordShape; ring
  have hj' : 2 - j + chordShape q = 1 + (q : ℝ) / 2 - j := by linarith
  unfold beta chord
  rw [Real.Gamma_two, one_mul, hq', hj', one_div, inv_div]
  generalize Real.Gamma (chordShape q) = u at hg ⊢
  field_simp

/-- Both half-moments follow from the same identity for all j < 2. -/
theorem chordLaw_moment (hq : 2 ≤ q) {j : ℝ} (hj : j < 2) :
    (∫ h, |h|^(-2 * j) ∂chordLaw q) = chord q j := by
  rcases hq.eq_or_lt with rfl | hq
  · have hg := Real.Gamma_pos_of_pos (sub_pos.mpr hj)
    rw [chordLaw_two, integral_dirac, abs_one, Real.one_rpow, chord,
      show 1 + ((2 : ℕ) : ℝ) / 2 = 2 by norm_num, Real.Gamma_two, mul_one, div_self hg.ne']
  · rw [chordLaw_integral hq (by fun_prop), ← beta_ratio hq j,
      ← beta_value (sub_pos.mpr hj) (chordShape_pos hq)]
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioo
    intro x hx
    have hx' := hx.1
    dsimp only
    rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_mul hx'.le,
      show (2-j)-1 = 1 + 1/2 * (-2*j) by ring, Real.rpow_add hx', Real.rpow_one]
    ring

theorem chordLaw_power (hq : 2 ≤ q) {j : ℝ} (hj : j < 2) :
    (∫ h, h^(-2 * j) ∂chordLaw q) = chord q j := by
  refine (integral_congr_ae ?_).trans (chordLaw_moment hq hj)
  filter_upwards [chordLaw_ae_pos q] with h hh
  simp only [abs_of_pos hh]

theorem chordLaw_inv (hq : 2 ≤ q) :
    (∫ h, |h|⁻¹ ∂chordLaw q) = chord q (1/2) := by
  simpa only [show (-2 * (1/2) : ℝ) = -1 by norm_num, Real.rpow_neg_one] using
    chordLaw_moment hq (show (1/2 : ℝ) < 2 by norm_num)

theorem chordLaw_mean (hq : 2 ≤ q) :
    (∫ h, |h| ∂chordLaw q) = chord q (-1/2) := by
  simpa only [show (-2 * (-1/2) : ℝ) = 1 by norm_num, Real.rpow_one] using
    chordLaw_moment hq (show (-1/2 : ℝ) < 2 by norm_num)

theorem chordLaw_inv_integrable (hq : 2 ≤ q) :
    Integrable (fun h : ℝ => |h|⁻¹) (chordLaw q) := by
  by_contra hn
  exact (chord_pos q (le_refl (1/2))).ne' ((chordLaw_inv hq).symm.trans (integral_undef hn))

theorem chordLaw_mean_integrable (hq : 2 ≤ q) :
    Integrable (fun h : ℝ => |h|) (chordLaw q) := by
  by_contra hn
  exact (chord_pos q (show (-1/2 : ℝ) ≤ 1/2 by norm_num)).ne'
    ((chordLaw_mean hq).symm.trans (integral_undef hn))

end Stacks.Moment
end
