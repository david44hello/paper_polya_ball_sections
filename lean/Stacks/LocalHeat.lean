-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.LocalAverage
public import Stacks.Resolve

@[expose] public noncomputable section
open Drum MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Stacks.LocalCount
variable {d : ℕ} {U : Set (Euc d)} {k r : ℝ} (S : Patch.Spectrum U k)

theorem resolvent : Step S :=
  fun _ hf _ ht => Resolve.step S hf ht

/-- A local spectral bound derived from variational modes. Neither the
geometry nor a positive lower bound on the volume enters the constant. -/
theorem kernel (hk : 0 < k) : ∀ᵐ z, S.ρ z ≤ constant d * k^d :=
  density_le (resolvent S) hk

theorem local_heat (hk : 0 < k) (V : Set (Euc d)) (hv : MeasurableSet V) :
    (∫ z in V, S.ρ z) ≤ constant d * k^d * vol (V ∩ U) := by
  have he : (∫ z in V, S.ρ z) = ∫ z in V ∩ U, S.ρ z := by
    rw [← integral_indicator hv,← integral_indicator (hv.inter S.domain.1.measurableSet)]
    apply integral_congr_ae
    refine Eventually.of_forall fun z => ?_
    by_cases h : z ∈ U
    · by_cases hz : z ∈ V
      · rw [indicator_of_mem hz,indicator_of_mem (show z ∈ V ∩ U from ⟨hz,h⟩)]
      rw [indicator_of_notMem hz,indicator_of_notMem (show z ∉ V ∩ U from fun he => hz he.1)]
    · simp [indicator,h,S.off z h]
  rw [he]
  have hfin : volume (V ∩ U) ≠ ⊤ := measure_ne_top_of_subset inter_subset_right S.domain.2.2.ne
  have h : (∫ z in V ∩ U, S.ρ z) ≤ ∫ _ in V ∩ U, constant d * k^d :=
    integral_mono_ae S.integrable.integrableOn (integrableOn_const hfin)
      (ae_restrict_of_ae (kernel S hk))
  rw [setIntegral_const,smul_eq_mul,mul_comm] at h
  exact h

theorem weighted (hk : 0 < k) {ψ : Euc d → ℝ}
    (hψ : ∀ z, ψ z ^ 2 ≤ 1) (hi : Integrable (fun z => ψ z ^ 2 * S.ρ z))
    {a : Euc d} (hr : 0 < r) (hs : tsupport ψ ⊆ Metric.ball a r) :
    (∫ z, ψ z ^ 2 * S.ρ z) ≤ constant d * k^d * (r^d * unitBallVol d) := by
  have he : (∫ z, ψ z ^ 2 * S.ρ z) ≤ ∫ z in Metric.ball a r, S.ρ z := by
    rw [← integral_indicator Metric.isOpen_ball.measurableSet]
    refine integral_mono hi (S.integrable.indicator Metric.isOpen_ball.measurableSet) fun z => ?_
    by_cases h : z ∈ Metric.ball a r
    · rw [indicator_of_mem h]
      exact mul_le_of_le_one_left (S.nonneg _) (hψ _)
    · have hz := image_eq_zero_of_notMem_tsupport (f := ψ) (fun hz => h (hs hz))
      simp [h,hz]
  apply he.trans
  refine (local_heat S hk _ Metric.isOpen_ball.measurableSet).trans ?_
  apply mul_le_mul_of_nonneg_left _ (mul_pos (constant_pos _) (pow_pos hk _)).le
  refine (measureReal_mono inter_subset_left Metric.isBounded_ball.measure_lt_top.ne).trans_eq ?_
  rw [measureReal_def,Measure.addHaar_ball_of_pos volume _ hr,finrank_euclideanSpace_fin,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
  rfl

theorem diagonal (ψ : Euc d → ℝ) :
    (∫ z, ψ z ^ 2 ∂S.diagonal) = ∫ z, ψ z ^ 2 * S.ρ z := by
  rw [Patch.Spectrum.diagonal,integral_withDensity_eq_integral_toReal_smul₀
    S.integrable.aemeasurable.ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [smul_eq_mul,fun z => ENNReal.toReal_ofReal (S.nonneg z)]
  exact integral_congr_ae (.of_forall fun _ => mul_comm _ _)

end Stacks.LocalCount
