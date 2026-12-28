-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.MomentLawRadial

@[expose] public section
noncomputable section

open MeasureTheory Real Set
open scoped ENNReal

namespace Stacks.Moment

open Drum

/-- Half-length of the chord of the unit ball over y in the perpendicular
space. It vanishes on the sphere and on lines missing the ball. -/
def halfLength {n : ℕ} (y : Euc n) : ℝ := √(1 - ‖y‖^2)

@[fun_prop]
theorem halfLength_continuous {n : ℕ} : Continuous (halfLength (n := n)) := by
  unfold halfLength
  fun_prop

theorem halfLength_sq {n : ℕ} {y : Euc n} (hy : y ∈ Metric.ball (0 : Euc n) 1) :
    halfLength y ^ 2 = 1 - ‖y‖^2 := by
  rw [Metric.mem_ball, dist_zero_right] at hy
  exact Real.sq_sqrt (by nlinarith [norm_nonneg y])

theorem halfLength_zero {n : ℕ} {y : Euc n} (hy : y ∉ Metric.ball (0 : Euc n) 1) :
    halfLength y = 0 := by
  rw [Metric.mem_ball, dist_zero_right, not_lt] at hy
  exact Real.sqrt_eq_zero_of_nonpos (by nlinarith)

/-- Integral of the squared half-length over the perpendicular ball in q−2
variables. Multiplication by π/2 gives the chord normalization in Lemma B4.2. -/
def chordVolume (q : ℕ) : ℝ := 2 * unitBallVol (q-2) / q

theorem chordVolume_pos {q : ℕ} (hq : 2 ≤ q) : 0 < chordVolume q := by
  have hq' : 0 < q := by omega
  have hv : 0 < unitBallVol (q-2) := ENNReal.toReal_pos
    (Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self one_pos⟩).ne'
    measure_ball_lt_top.ne
  unfold chordVolume
  positivity

theorem weighted_chords_add_two (n : ℕ) {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ y in Metric.ball (0 : Euc n) 1, halfLength y ^ 2 * f (halfLength y)) =
      (2 * unitBallVol n / ((n : ℝ) + 2)) * ∫ h, f h ∂chordLaw (n+2) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · have he : ∀ y : Euc 0, halfLength y = 1 := by
      intro y
      rw [Subsingleton.elim y 0]
      simp [halfLength]
    simp only [he, one_pow, one_mul, setIntegral_const, smul_eq_mul, Nat.cast_zero,
      zero_add, chordLaw_two, integral_dirac]
    change unitBallVol 0 * f 1 = _
    ring
  · have he :
        (∫ y in Metric.ball (0 : Euc n) 1, halfLength y ^ 2 * f (halfLength y)) =
        (∫ y in Metric.ball (0 : Euc n) 1, (1-‖y‖^2) * f (√(1-‖y‖^2))) := by
      apply setIntegral_congr_fun measurableSet_ball
      intro y hy
      dsimp only
      rw [halfLength_sq hy]
      rfl
    rw [he, chord_polar hn (fun u => (1-u^2) * f (√(1-u^2))), chordLaw_radial hn hf]
    field_simp

/-- For every measurable function of a chord half-length, integration with
the squared half-length weight is exactly the stated beta mixture. -/
theorem weighted_chords {q : ℕ} (hq : 2 ≤ q) {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ y in Metric.ball (0 : Euc (q-2)) 1, halfLength y ^ 2 * f (halfLength y)) =
      chordVolume q * ∫ h, f h ∂chordLaw q := by
  have he : ((q-2 : ℕ) : ℝ) + 2 = q := by
    rw [Nat.cast_sub hq, Nat.cast_ofNat, sub_add_cancel]
  rw [weighted_chords_add_two _ hf, Nat.sub_add_cancel hq, he]
  rfl

theorem weighted_chords_univ {q : ℕ} (hq : 2 ≤ q) {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ y : Euc (q-2), halfLength y ^ 2 * f (halfLength y)) =
      chordVolume q * ∫ h, f h ∂chordLaw q := by
  rw [← weighted_chords hq hf, ← integral_indicator measurableSet_ball]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun y => ?_
  by_cases hy : y ∈ Metric.ball (0 : Euc (q-2)) 1
  · simp [hy]
  · simp [hy, halfLength_zero hy]

/-- The unnormalized pushforward of squared half-length times perpendicular
Lebesgue measure. -/
def weightedChordMeasure (q : ℕ) : Measure ℝ :=
  (volume.withDensity (fun y : Euc (q-2) => ENNReal.ofReal (halfLength y ^ 2))).map halfLength

theorem weightedChordMeasure_integral {q : ℕ} (hq : 2 ≤ q) {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ h, f h ∂weightedChordMeasure q) = chordVolume q * ∫ h, f h ∂chordLaw q := by
  have hm : Measurable (fun y : Euc (q-2) => ENNReal.ofReal (halfLength y ^ 2)) := by
    fun_prop
  rw [weightedChordMeasure, integral_map halfLength_continuous.measurable.aemeasurable
    hf.aestronglyMeasurable, integral_withDensity_eq_integral_toReal_smul hm
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (sq_nonneg _)]
  exact weighted_chords_univ hq hf

theorem weightedChordMeasure_eq {q : ℕ} (hq : 2 ≤ q) :
    weightedChordMeasure q = ENNReal.ofReal (chordVolume q) • chordLaw q := by
  have hu : (weightedChordMeasure q).real univ = chordVolume q := by
    simpa only [integral_const, smul_eq_mul, mul_one, chordLaw_mass] using
      weightedChordMeasure_integral hq (f := fun _ => 1) measurable_const
  have hpos : 0 < (weightedChordMeasure q).real univ := hu.symm ▸ chordVolume_pos hq
  have hfin : IsFiniteMeasure (weightedChordMeasure q) :=
    ⟨(ENNReal.toReal_pos_iff.mp hpos).2.lt_top⟩
  ext s hs
  have he := weightedChordMeasure_integral hq
    (show Measurable (s.indicator (1 : ℝ → ℝ)) from measurable_one.indicator hs)
  rw [integral_indicator_one hs, integral_indicator_one hs] at he
  have he' := congrArg ENNReal.ofReal he
  rw [ENNReal.ofReal_mul (chordVolume_pos hq).le, Measure.real, Measure.real,
    ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_toReal (measure_ne_top _ _)] at he'
  exact he'

/-- Transfer integrability to the full perpendicular space. -/
theorem weighted_chords_integrable {q : ℕ} (hq : 2 ≤ q) {f : ℝ → ℝ}
    (hf : Measurable f) (hi : Integrable f (chordLaw q)) :
    Integrable (fun y : Euc (q-2) => halfLength y ^ 2 * f (halfLength y)) := by
  have h : Integrable f (weightedChordMeasure q) := by
    rw [weightedChordMeasure_eq hq]
    exact hi.smul_measure ENNReal.ofReal_ne_top
  have hm : Measurable (fun y : Euc (q-2) => ENNReal.ofReal (halfLength y ^ 2)) := by
    fun_prop
  rw [weightedChordMeasure, integrable_map_measure hf.aestronglyMeasurable
    halfLength_continuous.measurable.aemeasurable, integrable_withDensity_iff_integrable_smul' hm
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h
  simpa only [Function.comp_apply, smul_eq_mul, ENNReal.toReal_ofReal (sq_nonneg _)] using h

end Stacks.Moment
end
