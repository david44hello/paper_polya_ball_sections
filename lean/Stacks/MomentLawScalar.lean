-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.MomentLawRho
public import Stacks.MomentLawChords

@[expose] public section
noncomputable section

open MeasureTheory Real Set
open scoped ENNReal

namespace Stacks.Moment

open Stacks.Scalar Drum

/-- Measurability of the three one-dimensional integrals as the
displacement varies, including the moving domain in the third integral. -/
theorem measurable_W : Measurable W := by
  have hk : StronglyMeasurable (Function.uncurry kernel) := by
    unfold Function.uncurry kernel f
    fun_prop
  have hm : Measurable Iminus :=
    (hk.integral_prod_right (ν := volume.restrict {p : ℝ | |p| < 1})).measurable
  have hp : Measurable Iplus :=
    (hk.integral_prod_right (ν := volume.restrict {p : ℝ | 1 < |p|})).measurable
  have hz : Measurable Izero := by
    let s := {z : ℝ × ℝ | 1 < |z.2 + z.1|}
    have hs : MeasurableSet s := measurableSet_lt measurable_const (by fun_prop)
    have hi : StronglyMeasurable (s.indicator (fun z : ℝ × ℝ => f z.2)) :=
      (f_continuous.comp continuous_snd).stronglyMeasurable.indicator hs
    have he : Izero = fun x => ∫ p : ℝ, s.indicator (fun z => f z.2) (x,p) := by
      funext x
      rw [Izero, ← integral_indicator (measurableSet_lt measurable_const (by fun_prop))]
      rfl
    rw [he]
    exact (hi.integral_prod_right' (ν := volume)).measurable
  unfold W
  fun_prop

/-- A uniform lower bound suffices for integrability. Only the subtracted
semicircle integral can be negative after multiplication by its coefficient. -/
theorem scalar_lower {x : ℝ} (hx : 0 ≤ x) : -3/2 ≤ W x / (π/2) := by
  have h₁ : 0 ≤ Iminus x := integral_nonneg fun _ => by unfold kernel; positivity
  have h₂ : 0 ≤ Iplus x := integral_nonneg fun _ => by unfold kernel; positivity
  have h₃ : Izero x ≤ π/2 := by
    let u := max (-1 : ℝ) (1-x)
    have hl : -1 ≤ u := le_max_left _ _
    have hr : u ≤ 1 := max_le (by norm_num) (by linarith)
    have h := intervalIntegral.integral_nonneg (μ := volume) (f := f) hl
      (fun _ _ => Real.sqrt_nonneg _)
    rw [semicircle_int le_rfl hr hl] at h
    rw [Izero_eq hx]
    change Scalar.segment 1 - Scalar.segment u ≤ _
    have ha : Scalar.segment 1 = π/4 := by
      rw [Scalar.segment, f_right le_rfl, arcsin_one]
      ring
    have hb : Scalar.segment (-1) = -π/4 := by
      rw [Scalar.segment, f_left le_rfl, arcsin_neg_one]
      ring
    linarith
  apply (le_div_iff₀ (by positivity : 0 < π/2)).mpr
  unfold W
  linarith [show 0 ≤ 5*π/(3*√2) * Iplus x by positivity]

/-- The scalar multiplier after substituting the chord's half-length. -/
def chordMultiplier (z h : ℝ) : ℝ :=
  ∫ r, z^2 / (z^2 + h^2*r) ∂rho

theorem chordMultiplier_measurable (z : ℝ) : Measurable (chordMultiplier z) := by
  have hm : StronglyMeasurable (fun p : ℝ × ℝ => z^2 / (z^2 + p.1^2*p.2)) := by fun_prop
  exact (hm.integral_prod_right' (ν := rho)).measurable

theorem chordMultiplier_bounds (z h : ℝ) :
    0 ≤ chordMultiplier z h ∧ chordMultiplier z h ≤ 5.5192 := by
  have hl : ∀ᵐ r ∂rho, 0 ≤ z^2 / (z^2 + h^2*r) := by
    filter_upwards [rho_ae_pos] with r hr
    positivity
  have hu : ∀ᵐ r ∂rho, z^2 / (z^2 + h^2*r) ≤ 1 := by
    filter_upwards [rho_ae_pos] with r hr
    rcases eq_or_ne z 0 with rfl | hz
    · simp
    · exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_right (by positivity))
  have hm : Measurable (fun r : ℝ => z^2 / (z^2 + h^2*r)) := by fun_prop
  have hi := integrable_of_le_of_le hm.aestronglyMeasurable hl hu (integrable_const (0 : ℝ)) rho_unit.1
  refine ⟨integral_nonneg_of_ae hl, (integral_mono_ae hi rho_unit.1 hu).trans_eq ?_⟩
  rw [integral_const, smul_eq_mul, mul_one, rho_mass]

theorem chordMultiplier_integrable (q : ℕ) (z : ℝ) :
    Integrable (chordMultiplier z) (chordLaw q) :=
  integrable_of_le_of_le (chordMultiplier_measurable z).aestronglyMeasurable
    (Filter.Eventually.of_forall fun h => (chordMultiplier_bounds z h).1)
    (Filter.Eventually.of_forall fun h => (chordMultiplier_bounds z h).2)
    (integrable_const (0 : ℝ)) (integrable_const (5.5192 : ℝ))

theorem scalar_chord {z h : ℝ} (hz : 0 ≤ z) (hh : 0 < h) :
    W (z/h) / (π/2) ≤ chordMultiplier z h := by
  refine (scalar (div_nonneg hz hh.le)).trans_eq (integral_congr_ae ?_)
  filter_upwards [rho_ae_pos] with r hr
  rw [div_pow]
  field_simp

theorem scalar_chord_integrable (q : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    Integrable (fun h => W (z/h) / (π/2)) (chordLaw q) := by
  apply integrable_of_le_of_le ((measurable_W.comp (by fun_prop)).div_const _).aestronglyMeasurable
    _ _ (integrable_const (-3/2 : ℝ)) (chordMultiplier_integrable q z)
  · filter_upwards [chordLaw_ae_pos q] with h hh
    exact scalar_lower (div_nonneg hz hh.le)
  · filter_upwards [chordLaw_ae_pos q] with h hh
    exact scalar_chord hz hh

theorem weighted_scalar_integrable {q : ℕ} (hq : 2 ≤ q) {z : ℝ} (hz : 0 ≤ z) :
    Integrable (fun y : Euc (q-2) => halfLength y ^ 2 * W (z / halfLength y)) := by
  refine weighted_chords_integrable hq (f := fun h => W (z/h))
    (measurable_W.comp (by fun_prop)) ?_
  have hi := (scalar_chord_integrable q hz).mul_const (π/2)
  simpa only [div_mul_cancel₀ _ (by positivity : π/2 ≠ 0)] using hi

/-- The normalized weighted average in Lemma B4.2 after applying the
one-dimensional scalar inequality along each chord. -/
theorem weighted_scalar {q : ℕ} (hq : 2 ≤ q) {z : ℝ} (hz : 0 ≤ z) :
    (∫ y : Euc (q-2), halfLength y ^ 2 * W (z / halfLength y)) /
        (chordVolume q * (π/2)) ≤
      ∫ h, ∫ r, z^2 / (z^2 + h^2*r) ∂rho ∂chordLaw q := by
  have hm : Measurable (fun h : ℝ => W (z / h)) := measurable_W.comp (by fun_prop)
  rw [weighted_chords_univ hq hm, mul_div_mul_left _ _ (chordVolume_pos hq).ne',
    ← integral_div]
  apply integral_mono_ae (scalar_chord_integrable q hz) (chordMultiplier_integrable q z)
  filter_upwards [chordLaw_ae_pos q] with h hh
  exact scalar_chord hz hh

/-- Energy-scaled form for a displacement z = ‖ξ_perp‖ before averaging
over the coordinate axes. -/
theorem weighted_scalar_energy {q : ℕ} (hq : 2 ≤ q) {z t : ℝ} (hz : 0 ≤ z) (ht : 0 < t) :
    (∫ y : Euc (q-2), halfLength y ^ 2 * W (z / √t / halfLength y)) /
        (chordVolume q * (π/2)) ≤
      ∫ h, ∫ r, z^2 / (z^2 + t*h^2*r) ∂rho ∂chordLaw q := by
  refine (weighted_scalar hq (div_nonneg hz (Real.sqrt_nonneg t))).trans_eq
    (integral_congr_ae ?_)
  filter_upwards [chordLaw_ae_pos q] with h hh
  apply integral_congr_ae
  filter_upwards [rho_ae_pos] with r hr
  rw [div_pow, Real.sq_sqrt ht.le]
  field_simp

end Stacks.Moment
end
