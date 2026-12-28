-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Drum.Proofs.AxialClip
public import Stacks.Chord

@[expose] public section
noncomputable section

open MeasureTheory Real Set Filter

namespace Stacks.Cross

open Drum Drum.Axial

variable {n : ℕ}

/-- The exterior projection includes the unit sphere. In angular frequencies
the projected output at displacement `z` has frequency `p + z`. -/
def exteriorKernel (z : Euc n) : Euc n → ℝ :=
  {p | 1 ≤ ‖p + z‖}.indicator Chord.f

theorem exteriorKernel_integrable (z : Euc n) : Integrable (exteriorKernel z) := by
  unfold exteriorKernel
  have hi : Integrable (Chord.f (n := n)) := hemi_int
  apply hi.indicator
  exact measurableSet_le measurable_const (by fun_prop)

theorem exteriorKernel_bounds (z p : Euc n) :
    0 ≤ exteriorKernel z p ∧ exteriorKernel z p ≤ Chord.f p := by
  have hp : 0 ≤ Chord.f p := Real.sqrt_nonneg _
  by_cases h : p ∈ {p | 1 ≤ ‖p + z‖}
  · rw [exteriorKernel, indicator_of_mem h]
    exact ⟨hp, le_rfl⟩
  · rw [exteriorKernel, indicator_of_notMem h]
    exact ⟨le_rfl, hp⟩

theorem ae_off_sphere (hn : 1 ≤ n) (z : Euc n) :
    ∀ᵐ p : Euc n ∂volume, ‖p + z‖ ≠ 1 := by
  have : NeZero n := ⟨by omega⟩
  rw [ae_iff]
  refine measure_mono_null ?_ (Measure.addHaar_sphere volume (-z) 1)
  intro p hp
  rw [Metric.mem_sphere, dist_eq_norm, sub_neg_eq_add]
  exact not_not.mp hp

/-- Removing the boundary recovers the strict exterior in Lemma B3.1. -/
theorem Izero_eq_integral (hn : 1 ≤ n) (z : Euc n) :
    Chord.Izero z = ∫ p, exteriorKernel z p := by
  rw [Chord.Izero_eq]
  apply integral_congr_ae
  filter_upwards [ae_off_sphere hn z] with p hp
  simp only [Chord.zeroKernel, exteriorKernel, Set.indicator, Set.mem_ofPred_eq,
    hp.symm.le_iff_lt]

theorem Izero_bounds (hn : 1 ≤ n) (z : Euc n) :
    0 ≤ Chord.Izero z ∧ Chord.Izero z ≤ Chord.J n := by
  rw [Izero_eq_integral hn]
  exact ⟨integral_nonneg fun p => (exteriorKernel_bounds z p).1,
    integral_mono (exteriorKernel_integrable z) hemi_int fun p => (exteriorKernel_bounds z p).2⟩

theorem Izero_continuous (hn : 1 ≤ n) : Continuous (Chord.Izero (n := n)) := by
  rw [show Chord.Izero (n := n) = fun y => ∫ p, exteriorKernel y p from
    funext (Izero_eq_integral hn), continuous_iff_continuousAt]
  intro z
  refine continuousAt_of_dominated (F := exteriorKernel)
    (Eventually.of_forall fun y => (exteriorKernel_integrable y).aestronglyMeasurable)
    ?_ (show Integrable (Chord.f (n := n)) from hemi_int) ?_
  · exact Eventually.of_forall fun y => ae_of_all _ fun p => by
      obtain ⟨h₀, h₁⟩ := exteriorKernel_bounds y p
      rwa [Real.norm_of_nonneg h₀]
  · filter_upwards [ae_off_sphere hn z] with p hp
    have hc : ContinuousAt (fun y => ‖p + y‖) z := by fun_prop
    have h1 : ContinuousAt (fun _ : Euc n => (1 : ℝ)) z := continuousAt_const
    rcases lt_or_gt_of_ne hp with h | h
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [hc.eventually_lt h1 h] with y hy
      rw [exteriorKernel, indicator_of_notMem (by exact not_le.mpr hy)]
    · refine (continuousAt_const (y := Chord.f p)).congr ?_
      filter_upwards [h1.eventually_lt hc h] with y hy
      rw [exteriorKernel, indicator_of_mem (by exact hy.le)]

/-- Integrability before division by the angular-frequency volume factor. -/
theorem costI_zero_int (hn : 1 ≤ n) {S : Set (Euc n)}
    (ho : IsOpen S) (hb : Bornology.IsBounded S) :
    Integrable (fun ξ => Chord.Izero ((2 * π) • ξ) * ‖ceP S ξ‖ ^ 2) := by
  have hi := (cePlancherel ho.measurableSet hb.measure_lt_top).1
  have hc : Continuous (fun ξ : Euc n => Chord.Izero ((2 * π) • ξ)) :=
    (Izero_continuous hn).comp (by fun_prop)
  refine (hi.const_mul (Chord.J n)).mono'
    (hc.aestronglyMeasurable.mul hi.aestronglyMeasurable) (ae_of_all _ fun ξ => ?_)
  obtain ⟨h₀, h₁⟩ := Izero_bounds hn ((2 * π) • ξ)
  rw [Real.norm_of_nonneg (mul_nonneg h₀ (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_right h₁ (sq_nonneg _)

/-- Shear to the frequency difference `z` in cycles. The square of the
input multiplier is the hemisphere, evaluated in angular frequencies. -/
theorem clip_plane_sq (S : Set (Euc n)) (z p : Euc n) :
    ‖clipK (exterior n) (planeK S) (z + p) p‖ ^ 2 =
      exteriorKernel (rad z) (rad p) * ‖ceP S z‖ ^ 2 := by
  have he : z + p ∈ exterior n ↔ rad p ∈ {u | 1 ≤ ‖u + rad z‖} := by
    simp only [exterior, Set.mem_ofPred_eq, rad, smul_add, add_comm z p]
  by_cases h : z + p ∈ exterior n
  · rw [clipK, indicator_of_mem h, exteriorKernel, indicator_of_mem (he.mp h), planeK,
      add_sub_cancel_right, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      low, Real.sq_sqrt (by unfold hemi; positivity)]
    rfl
  · rw [clipK, indicator_of_notMem h, exteriorKernel, indicator_of_notMem (mt he.mpr h)]
    simp

theorem clip_plane_integrable (S : Set (Euc n)) (z : Euc n) :
    Integrable (fun p => ‖clipK (exterior n) (planeK S) (z + p) p‖ ^ 2) := by
  simp_rw [clip_plane_sq]
  exact ((exteriorKernel_integrable (rad z)).comp_smul
    (show (2 : ℝ) * π ≠ 0 by positivity)).mul_const _

/-- Dilation of the input frequency contributes one inverse Jacobian.
The Fourier transform in `costI` still uses cycles. -/
theorem clip_plane_integral (hn : 1 ≤ n) (S : Set (Euc n)) (z : Euc n) :
    (∫ p, ‖clipK (exterior n) (planeK S) (z + p) p‖ ^ 2) =
      Chord.Izero (rad z) * ‖ceP S z‖ ^ 2 / (2 * π) ^ n := by
  simp_rw [clip_plane_sq]
  unfold rad
  rw [integral_mul_const, Measure.integral_comp_smul volume
    (exteriorKernel ((2 * π) • z)) (2 * π), finrank_euclideanSpace_fin, smul_eq_mul,
    abs_of_pos (by positivity), Izero_eq_integral hn]
  ring

theorem clip_plane_cost (hn : 1 ≤ n) {S : Set (Euc n)}
    (ho : IsOpen S) (hb : Bornology.IsBounded S) :
    massK (clipK (exterior n) (planeK S)) = costI S Chord.Izero := by
  have hm := (clip_cost (exterior_meas n) (plane_cost ho hb).1).1
  unfold costI
  rw [← integral_div]
  exact (integral_kernel hm (clip_plane_integrable S)
    ((costI_zero_int hn ho hb).div_const _) (clip_plane_integral hn S)).2

/-- The exterior output of the interior commutator accounts for the
`Izero` term in Lemma B3.1 before combining the coefficients. -/
theorem cross_cost {n : ℕ} (hn : 1 ≤ n) {S : Set (Drum.Euc n)}
    (ho : IsOpen S) (hb : Bornology.IsBounded S) :
    massK (clipK (exterior n) (inK S)) = costI S Stacks.Chord.Izero := by
  rw [Drum.Axial.cross_cost]
  exact clip_plane_cost hn ho hb

end Stacks.Cross
end
