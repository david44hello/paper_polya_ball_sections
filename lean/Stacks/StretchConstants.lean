-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.StretchChange

@[expose] public section

noncomputable section
namespace Stacks.Stretch

open Drum MeasureTheory Filter Set Topology
open scoped ContDiff ENNReal
open Classical

variable {m p : ℕ} {k : ℝ}

theorem power_sqrt (k t : ℝ) (p : ℕ) :
    powerWeight k p t = (√(k^2-t))^p := by
  rw [powerWeight, show (p : ℝ) / 2 = 1 / 2 * p by ring,
    Real.rpow_mul_natCast (le_max_right _ _), ← Real.sqrt_eq_rpow]
  rcases le_total 0 (k^2 - t) with h | h
  · rw [max_eq_left h]
  · rw [max_eq_right h, Real.sqrt_zero, Real.sqrt_eq_zero_of_nonpos h]

theorem ball_cross_sections (hp : 0 < p) (hk : 0 < k) (m : ℕ) :
    Integrable (fun ξ : Euc m => powerWeight k p (kinetic ξ)) ∧
    unitBallVol p * (∫ ξ : Euc m, powerWeight k p (kinetic ξ)) =
      unitBallVol (m+p) * k^(m+p) := by
  let _ : NeZero p := ⟨hp.ne'⟩
  let _ : NeZero (m+p) := ⟨by omega⟩
  let B := Metric.ball (0 : WithLp 2 (Euc m × Euc p)) k
  let f := B.indicator (1 : WithLp 2 (Euc m × Euc p) → ℝ)
  have hi : Integrable f := (integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr
    (integrableOn_const measure_ball_lt_top.ne)
  let g := f ∘ WithLp.toLp 2
  have hg : Integrable g (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact ((WithLp.volume_preserving_toLp _ _).integrable_comp hi.aestronglyMeasurable).mpr hi
  have eq : (fun ξ => ∫ y, g (ξ, y)) =
      fun ξ : Euc m => unitBallVol p * powerWeight k p (kinetic ξ) := by
    funext ξ
    let R := √(k^2 - kinetic ξ)
    have he : (fun y => g (ξ,y)) =
        (Metric.ball (0 : Euc p) R).indicator (1 : Euc p → ℝ) := by
      funext y
      have he' : WithLp.toLp 2 (ξ,y) ∈ B ↔ y ∈ Metric.ball (0 : Euc p) R := by
        rw [show B = Metric.ball _ k from rfl, Metric.mem_ball, Metric.mem_ball,
          dist_zero_right, dist_zero_right, ← sq_lt_sq₀ (norm_nonneg _) hk.le,
          WithLp.prod_norm_sq_eq_of_L2, Real.lt_sqrt (norm_nonneg _)]
        change ‖ξ‖^2 + ‖y‖^2 < k^2 ↔ ‖y‖^2 < k^2 - ‖ξ‖^2
        constructor <;> intro h <;> linarith
      by_cases h : WithLp.toLp 2 (ξ,y) ∈ B
      · change B.indicator 1 (WithLp.toLp 2 (ξ,y)) = _
        rw [indicator_of_mem h, indicator_of_mem (he'.mp h)]
        rfl
      · exact (indicator_of_notMem h _).trans (indicator_of_notMem (mt he'.mpr h) _).symm
    rw [he, integral_indicator_one Metric.isOpen_ball.measurableSet, measureReal_def,
      Measure.addHaar_ball _ _ (Real.sqrt_nonneg _), finrank_euclideanSpace_fin,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (Real.sqrt_nonneg _) _),
      power_sqrt, mul_comm]
    rfl
  constructor
  · have ht := hg.integral_prod_left
    rw [eq] at ht
    have hv : 0 < unitBallVol p := ENNReal.toReal_pos
      (Metric.measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
    simpa only [← mul_assoc, inv_mul_cancel₀ hv.ne', one_mul] using
      ht.const_mul (unitBallVol p)⁻¹
  · have hv : (∫ w, g w) = volume.real B := by
      unfold g
      rw [Function.comp_def, (WithLp.volume_preserving_toLp _ _).integral_comp
        (MeasurableEquiv.toLp 2 _).measurableEmbedding]
      exact integral_indicator_one Metric.isOpen_ball.measurableSet
    rw [Measure.volume_eq_prod, integral_prod g hg, eq, integral_const_mul] at hv
    rw [hv, measureReal_def, Measure.addHaar_ball _ _ hk.le,
      (WithLp.linearEquiv 2 ℝ (Euc m × Euc p)).finrank_eq, Module.finrank_prod,
      finrank_euclideanSpace_fin, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hk.le _), mul_comm]
    unfold unitBallVol
    rw [InnerProductSpace.volume_ball, InnerProductSpace.volume_ball,
      (WithLp.linearEquiv 2 ℝ (Euc m × Euc p)).finrank_eq, Module.finrank_prod,
      finrank_euclideanSpace_fin, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]

theorem power_integral (m : ℕ) (hp : 0 < p) : PowerIntegral m p := by
  intro k hk
  obtain ⟨hi, he⟩ := ball_cross_sections hp hk m
  refine ⟨hi, ?_⟩
  unfold c
  rw [div_mul_eq_mul_div, he, pow_add (2 * Real.pi)]
  have := Real.pi_pos
  field_simp

theorem real_axis : Nonempty (ℝ ≃ₗᵢ[ℝ] Euc 1) := by
  rw [← Module.finrank_self ℝ]
  exact ⟨(stdOrthonormalBasis ℝ ℝ).repr⟩

theorem volume_one : unitBallVol 1 = 2 := by
  obtain ⟨e⟩ := real_axis
  have h := e.measurePreserving.measure_preimage
    (Metric.isOpen_ball (x := (0 : Euc 1)) (ε := 1)).measurableSet.nullMeasurableSet
  have he : e ⁻¹' Metric.ball 0 1 = Metric.ball (0 : ℝ) 1 := by
    ext x
    simp [Metric.mem_ball]
  rw [he] at h
  unfold unitBallVol
  rw [← h, Real.volume_ball]
  norm_num

theorem slice_constant (hm : 0 < m) : SliceConstant m := by
  intro k hk
  obtain ⟨hi, he⟩ := power_integral 1 hm k hk
  obtain ⟨e⟩ := real_axis
  let f := fun t : ℝ => c m * (√(k^2-t^2))^m
  have eq : (fun ξ : Euc 1 => c m * powerWeight k m (kinetic ξ)) ∘ e = f := by
    funext t
    simp [power_sqrt, kinetic, f, Real.norm_eq_abs]
  have hf : Integrable f := by
    rw [← eq]
    exact (e.measurePreserving.integrable_comp (hi.const_mul (c m)).aestronglyMeasurable).mpr
      (hi.const_mul _)
  have hfull : (∫ t, f t) = (2 * Real.pi) * (c (m+1) * k^(m+1)) := by
    rw [← eq]
    exact (e.measurePreserving.integral_comp e.toMeasurableEquiv.measurableEmbedding
      (fun ξ => c m * powerWeight k m (kinetic ξ))).trans (by
        rw [integral_const_mul, he, pow_one, Nat.add_comm 1 m])
  have hneg : (∫ t in Ioi 0, f t) = ∫ t in Iic 0, f t := by
    simpa [f] using integral_comp_neg_Ioi 0 f
  have hsum := integral_add_compl (measurableSet_Ioi (a := 0)) hf
  rw [compl_Ioi, ← hneg, hfull] at hsum
  have hcut : (∫ t in Ioo 0 k, f t) = ∫ t in Ioi 0, f t := by
    rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro t
    by_cases ht : 0 < t
    · rw [indicator_of_mem (show t ∈ Ioi 0 from ht)]
      by_cases htk : t < k
      · exact indicator_of_mem (show t ∈ Ioo 0 k from ⟨ht, htk⟩) _
      · rw [indicator_of_notMem (show t ∉ Ioo 0 k from fun h => htk h.2)]
        have hn : k^2 - t^2 ≤ 0 := by nlinarith [le_of_not_gt htk]
        simp [f, Real.sqrt_eq_zero_of_nonpos hn, zero_pow hm.ne']
    · rw [indicator_of_notMem (show t ∉ Ioo 0 k from fun h => ht h.1),
        indicator_of_notMem (show t ∉ Ioi 0 from ht)]
  change c 1 * (∫ t in Ioo 0 k, f t) = _
  rw [hcut, show c 1 = 2/(2*Real.pi) by rw [c, volume_one, pow_one],
    div_mul_eq_mul_div, div_eq_iff (by positivity)]
  linarith

end Stacks.Stretch
end
