-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.Balance
public import Stacks.Average

@[expose] public noncomputable section
open MeasureTheory Real Set Drum Stacks.Scalar
open scoped ENNReal
namespace Stacks.Moment

/-- Law of the two positive scales in Lemma B4.2. -/
def scales (q : ℕ) := (chordLaw q).prod rho

instance (q : ℕ) : IsFiniteMeasure (scales q) := by unfold scales; infer_instance

/-- The absolute values keep the extension bounded outside the support
of the measures. Both scales are strictly positive almost everywhere. -/
def multiplier (t v : ℝ) (w : ℝ × ℝ) :=
  |v| / (|v| + |t| * w.1^2 * |w.2|)

theorem multiplier_bounds (t v : ℝ) (w : ℝ × ℝ) :
    0 ≤ multiplier t v w ∧ multiplier t v w ≤ 1 := by
  unfold multiplier
  refine ⟨by positivity, ?_⟩
  have h : 0 ≤ |t| * w.1^2 * |w.2| := by positivity
  by_cases he : |v| + |t| * w.1^2 * |w.2| = 0
  · simp [he]
  exact (div_le_one ((show 0 ≤ |v| + |t| * w.1^2 * |w.2| by positivity).lt_of_ne
    (Ne.symm he))).mpr (le_add_of_nonneg_right h)

theorem multiplier_int {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {v : α → ℝ} (hv : Measurable v) {w : α → ℝ × ℝ} (hw : Measurable w) (t : ℝ) :
    Integrable (fun i => multiplier t (v i) (w i)) μ := by
  refine (integrable_const (1:ℝ) : Integrable (fun _ => (1:ℝ)) μ).mono' ?_ ?_
  · unfold multiplier
    exact (show Measurable (fun i => |v i| / (|v i| + |t| * (w i).1^2 * |(w i).2|)) by
      fun_prop).aestronglyMeasurable
  filter_upwards [] with i
  rw [Real.norm_eq_abs, abs_of_nonneg (multiplier_bounds _ _ _).1]
  exact (multiplier_bounds _ _ _).2

def mixed (q : ℕ) (t v : ℝ) := ∫ w, multiplier t v w ∂scales q

theorem mixed_eq (q : ℕ) {t v : ℝ} (ht : 0 < t) (hv : 0 ≤ v) :
    mixed q t v = ∫ h, ∫ r, v / (v + t*h^2*r) ∂rho ∂chordLaw q := by
  have hi : Integrable (multiplier t v) (scales q) :=
    multiplier_int (measurable_const (a := v)) measurable_id t
  unfold mixed scales at *
  rw [integral_prod _ hi]
  refine integral_congr_ae (ae_of_all _ fun h => integral_congr_ae ?_)
  filter_upwards [rho_ae_pos] with r hr
  simp [multiplier, abs_of_pos ht, abs_of_nonneg hv, abs_of_pos hr]

/-- Integrating the chord average with the actual distribution of the
half-length. The base has dimension q−2, including zero when q=2. -/
theorem chord_bound {q : ℕ} (hq : 2 ≤ q) {z t : ℝ} (hz : 0 ≤ z) (ht : 0 < t) :
    (∫ y : Euc (q-2), halfLength y ^ 2 * W (z / √t / halfLength y)) /
        (chordVolume q * (π/2)) ≤ mixed q t (z^2) := by
  rw [mixed_eq q ht (sq_nonneg _)]
  exact weighted_scalar_energy hq hz ht

/-- Averaging the perpendicular projections in Lemma B4.2. -/
theorem projection_mixed {q : ℕ} (hq : 2 ≤ q) {t : ℝ} (ht : 0 < t)
    (x : Fin q → ℝ) (hx : ∀ i, 0 ≤ x i) :
    let S := ∑ i, x i
    let avg := ((q:ℝ)-1) * S / q
    (∑ i, mixed q t (S-x i)) / q ≤ mixed q t avg := by
  intro S avg
  have hq' : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => hx i
  have hsub (i : Fin q) : 0 ≤ S-x i :=
    sub_nonneg.mpr (Finset.single_le_sum (fun j _ => hx j) (Finset.mem_univ i))
  have havg : 0 ≤ avg := div_nonneg (mul_nonneg (by linarith) hS) (by positivity)
  have hi (a : ℝ) : Integrable (multiplier t a) (scales q) :=
    multiplier_int (measurable_const (a := a)) measurable_id t
  unfold mixed
  rw [← integral_finsetSum _ (fun _ _ => hi _), ← integral_div]
  refine integral_mono_ae ((integrable_finsetSum _ (fun _ _ => hi _)).div_const _) (hi _) ?_
  unfold scales
  refine (Measure.ae_prod_iff_ae_ae ?_).mpr ?_
  · exact (show MeasurableSet {w : ℝ × ℝ |
        (∑ i, multiplier t (S-x i) w) / (q : ℝ) ≤ multiplier t avg w} by
      unfold multiplier; apply measurableSet_le <;> fun_prop)
  filter_upwards [chordLaw_ae_pos q] with h hh
  filter_upwards [rho_ae_pos] with r hr
  simp only [multiplier, fun i => abs_of_nonneg (hsub i), abs_of_nonneg havg, abs_of_pos ht, abs_of_pos hr]
  exact Average.chord_projection hq (t*h^2*r) (by positivity) x hx

end Stacks.Moment
