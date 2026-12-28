-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.Domains
public import Stacks.JointBound
public import Stacks.JointScore

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology Drum
open scoped ENNReal ContDiff BigOperators RealInnerProductSpace

namespace Stacks.Joint

/-! ## 1. Free resolvent via the Gaussian heat-kernel mixture -/

/-- Shifted indicator random variable `1_B(u - z)` on `(t, z) ∈ ℝ × ℝ^q`. -/
def shiftedIndicator {q : ℕ} (B : Set (Euc q)) (u : Euc q) (p : ℝ × Euc q) : ℝ :=
  B.indicator (fun _ => (1 : ℝ)) (u - p.2)

/-- Heat evolution `w_t(u) = ∫_{y ∈ B} p_α(t, u - y) dy` of `1_B` at scale `α, t > 0`. -/
def heatIndicator {q : ℕ} (B : Set (Euc q)) (α t : ℝ) (u : Euc q) : ℝ :=
  ∫ y in B, gaussKernel q α t (u - y)

/-- Free resolvent `w(u) = ((1 - s l² Δ)⁻¹ 1_B)(u) = E[1_B(u - Z)]` on `ℝ^q`. -/
def freeResolvent {q : ℕ} (B : Set (Euc q)) (s l : ℝ) (u : Euc q) : ℝ :=
  ∫ p, shiftedIndicator B u p * mixDensity q s l p ∂(mixBaseMeasure q)

theorem shiftedIndicator_bounds {q : ℕ} (B : Set (Euc q)) (u : Euc q) (p : ℝ × Euc q) :
    0 ≤ shiftedIndicator B u p ∧ shiftedIndicator B u p ≤ 1 := by
  unfold shiftedIndicator
  by_cases h : u - p.2 ∈ B <;> simp [h]

theorem measurable_shiftedIndicator {q : ℕ} {B : Set (Euc q)} (hB : MeasurableSet B) (u : Euc q) :
    Measurable (shiftedIndicator B u) :=
  (measurable_const.indicator hB).comp (measurable_const.sub measurable_snd)

theorem integrable_shiftedIndicator_mixDensity {q : ℕ} {B : Set (Euc q)} {s l : ℝ}
    (hs : 0 < s) (hl : 0 < l) (hB : MeasurableSet B) (u : Euc q) :
    Integrable (fun p => shiftedIndicator B u p * mixDensity q s l p) (mixBaseMeasure q) := by
  refine (integrable_mixDensity hs hl).mono' ?_ ?_
  · exact (measurable_shiftedIndicator hB u).aestronglyMeasurable.mul
      (integrable_mixDensity hs hl).aestronglyMeasurable
  · filter_upwards [ae_mixDensity_nonneg hs hl] with p hρ0
    obtain ⟨h0, h1⟩ := shiftedIndicator_bounds B u p
    rw [Real.norm_of_nonneg (mul_nonneg h0 hρ0)]
    calc shiftedIndicator B u p * mixDensity q s l p
        ≤ 1 * mixDensity q s l p := mul_le_mul_of_nonneg_right h1 hρ0
      _ = mixDensity q s l p := one_mul _

theorem integrable_shiftedIndicator_scoreVar_mixDensity {q : ℕ} {B : Set (Euc q)} {s l : ℝ}
    (hs : 0 < s) (hl : 0 < l) (hB : MeasurableSet B) (u e : Euc q) :
    Integrable (fun p => shiftedIndicator B u p * scoreVar s l e p * mixDensity q s l p)
      (mixBaseMeasure q) := by
  refine (integrable_scoreVar_mixDensity hs hl e).norm.mono' ?_ ?_
  · have hm1 := (measurable_shiftedIndicator hB u).aestronglyMeasurable (μ := mixBaseMeasure q)
    have hm2 := (integrable_scoreVar_mixDensity hs hl e).aestronglyMeasurable
    refine (hm1.mul hm2).congr (ae_of_all _ fun p => ?_)
    simp only [Pi.mul_apply]
    ring
  · filter_upwards with p
    obtain ⟨h0, h1⟩ := shiftedIndicator_bounds B u p
    rw [show shiftedIndicator B u p * scoreVar s l e p * mixDensity q s l p =
        shiftedIndicator B u p * (scoreVar s l e p * mixDensity q s l p) by ring,
      norm_mul, Real.norm_of_nonneg h0]
    calc shiftedIndicator B u p * ‖scoreVar s l e p * mixDensity q s l p‖
        ≤ 1 * ‖scoreVar s l e p * mixDensity q s l p‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ = ‖scoreVar s l e p * mixDensity q s l p‖ := one_mul _

theorem freeResolvent_bounds {q : ℕ} {B : Set (Euc q)} {s l : ℝ}
    (hs : 0 < s) (hl : 0 < l) (hB : MeasurableSet B) (u : Euc q) :
    0 ≤ freeResolvent B s l u ∧ freeResolvent B s l u ≤ 1 := by
  unfold freeResolvent
  refine ⟨?_, ?_⟩
  · refine integral_nonneg_of_ae ?_
    filter_upwards [ae_mixDensity_nonneg hs hl] with p hρ0
    exact mul_nonneg (shiftedIndicator_bounds B u p).1 hρ0
  · rw [← integral_mixDensity hs hl]
    refine integral_mono_ae (integrable_shiftedIndicator_mixDensity hs hl hB u)
      (integrable_mixDensity hs hl) ?_
    filter_upwards [ae_mixDensity_nonneg hs hl] with p hρ0
    calc shiftedIndicator B u p * mixDensity q s l p
        ≤ 1 * mixDensity q s l p :=
          mul_le_mul_of_nonneg_right (shiftedIndicator_bounds B u p).2 hρ0
      _ = mixDensity q s l p := one_mul _

theorem heatIndicator_eq_integral_sub {q : ℕ} {B : Set (Euc q)} (hB : MeasurableSet B)
    (α t : ℝ) (u : Euc q) :
    heatIndicator B α t u =
      ∫ z : Euc q, B.indicator (fun _ => (1 : ℝ)) (u - z) * gaussKernel q α t z := by
  unfold heatIndicator
  rw [← integral_indicator hB, ← integral_sub_left_eq_self _ volume u]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  by_cases hz : u - z ∈ B <;> simp [hz]

theorem integrableOn_gaussKernel_sub {q : ℕ} {B : Set (Euc q)} {α t : ℝ}
    (hα : 0 < α) (ht : 0 < t) (u : Euc q) :
    IntegrableOn (fun y : Euc q => gaussKernel q α t (u - y)) B :=
  ((integrable_gaussKernel hα ht).comp_sub_left u).integrableOn

theorem heatIndicator_bounds {q : ℕ} {B : Set (Euc q)} {α t : ℝ}
    (hα : 0 < α) (ht : 0 < t) (hB : MeasurableSet B) (u : Euc q) :
    0 ≤ heatIndicator B α t u ∧ heatIndicator B α t u ≤ 1 := by
  rw [heatIndicator_eq_integral_sub hB]
  have hint : Integrable (fun z : Euc q =>
      B.indicator (fun _ => (1 : ℝ)) (u - z) * gaussKernel q α t z) := by
    refine (integrable_gaussKernel hα ht).mono' ?_ ?_
    · exact ((measurable_const.indicator hB).comp (measurable_const.sub measurable_id)
        |>.aestronglyMeasurable).mul (integrable_gaussKernel hα ht).aestronglyMeasurable
    · filter_upwards with z
      by_cases hz : u - z ∈ B
      · simp [hz, Real.norm_of_nonneg (gaussKernel_nonneg hα ht z)]
      · simp [hz, gaussKernel_nonneg hα ht z]
  refine ⟨integral_nonneg fun z => ?_, ?_⟩
  · by_cases hz : u - z ∈ B <;> simp [hz, gaussKernel_nonneg hα ht z]
  · calc ∫ z : Euc q, B.indicator (fun _ => (1 : ℝ)) (u - z) * gaussKernel q α t z
        ≤ ∫ z : Euc q, gaussKernel q α t z := by
          refine integral_mono hint (integrable_gaussKernel hα ht) fun z => ?_
          by_cases hz : u - z ∈ B <;> simp [hz, gaussKernel_nonneg hα ht z]
      _ = 1 := integral_gaussKernel hα ht

theorem freeResolvent_eq_integral_heatIndicator {q : ℕ} {B : Set (Euc q)} {s l : ℝ}
    (hs : 0 < s) (hl : 0 < l) (hB : MeasurableSet B) (u : Euc q) :
    freeResolvent B s l u =
      ∫ t in Ioi (0 : ℝ), Real.exp (-t) * heatIndicator B (s * l ^ 2) t u := by
  unfold freeResolvent mixBaseMeasure
  rw [integral_prod _ (integrable_shiftedIndicator_mixDensity hs hl hB u)]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  unfold shiftedIndicator mixDensity
  dsimp only
  rw [heatIndicator_eq_integral_sub hB, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  ring

/-! ## 2. Everywhere Fréchet differentiability and the score derivative identity -/

theorem hasFDerivAt_gaussKernel_sub {q : ℕ} {α t : ℝ} (hα : 0 < α) (ht : 0 < t)
    (y u : Euc q) :
    HasFDerivAt (fun x : Euc q => gaussKernel q α t (x - y))
      ((- (gaussKernel q α t (u - y) / (2 * α * t)) : ℝ) • innerSL ℝ (u - y)) u := by
  have hsub : HasFDerivAt (fun x : Euc q => x - y) (ContinuousLinearMap.id ℝ (Euc q)) u :=
    (hasFDerivAt_id u).sub_const y
  have hnorm2 : HasFDerivAt (fun x : Euc q => ‖x - y‖ ^ 2) ((2 : ℝ) • innerSL ℝ (u - y)) u := by
    refine hsub.norm_sq.congr_fderiv ?_
    ext h
    simp [two_smul]
  have harg : HasFDerivAt (fun x : Euc q => - ‖x - y‖ ^ 2 / (4 * α * t))
      ((- (4 * α * t)⁻¹ : ℝ) • ((2 : ℝ) • innerSL ℝ (u - y))) u := by
    have h1 : (fun x : Euc q => - ‖x - y‖ ^ 2 / (4 * α * t)) =
        fun x : Euc q => (- (4 * α * t)⁻¹) * ‖x - y‖ ^ 2 := by
      ext x; ring
    rw [h1]
    exact hnorm2.const_mul (- (4 * α * t)⁻¹)
  have hexp : HasFDerivAt (fun x : Euc q => Real.exp (- ‖x - y‖ ^ 2 / (4 * α * t)))
      (Real.exp (- ‖u - y‖ ^ 2 / (4 * α * t)) •
        ((- (4 * α * t)⁻¹ : ℝ) • ((2 : ℝ) • innerSL ℝ (u - y)))) u :=
    harg.exp
  have htot := hexp.const_mul ((4 * Real.pi * α * t) ^ (-(q : ℝ) / 2))
  have hfn : (fun x : Euc q => (4 * Real.pi * α * t) ^ (-(q : ℝ) / 2) *
      Real.exp (- ‖x - y‖ ^ 2 / (4 * α * t))) =
      fun x : Euc q => gaussKernel q α t (x - y) := rfl
  rw [hfn] at htot
  refine htot.congr_fderiv ?_
  ext h
  simp [gaussKernel]
  field_simp [hα.ne', ht.ne']
  ring

theorem norm_fderiv_gaussKernel_sub_le {q : ℕ} {α t : ℝ} (hα : 0 < α) (ht : 0 < t)
    (y u : Euc q) :
    ‖((- (gaussKernel q α t (u - y) / (2 * α * t)) : ℝ) • innerSL ℝ (u - y))‖ ≤
      (4 * Real.pi * α * t) ^ (-(q : ℝ) / 2) * (Real.sqrt (α * t))⁻¹ := by
  have hnorm_inner : ‖innerSL ℝ (u - y)‖ ≤ ‖u - y‖ := by
    have h1 : ‖innerSL ℝ (E := Euc q)‖ ≤ 1 := norm_innerSL_le ℝ
    calc ‖innerSL ℝ (u - y)‖ ≤ ‖innerSL ℝ (E := Euc q)‖ * ‖u - y‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖u - y‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ = ‖u - y‖ := one_mul _
  rw [norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg (div_nonneg (gaussKernel_nonneg hα ht (u - y)) (by positivity))]
  set r : ℝ := ‖u - y‖ / Real.sqrt (4 * α * t)
  have hr_exp : r * Real.exp (- ‖u - y‖ ^ 2 / (4 * α * t)) ≤ 1 := by
    have hsq : 0 ≤ (r - 1) ^ 2 := sq_nonneg _
    have hr1 : r ≤ r ^ 2 + 1 := by nlinarith
    have hr2 : r ^ 2 = ‖u - y‖ ^ 2 / (4 * α * t) := by
      simp only [r]
      rw [div_pow, Real.sq_sqrt (by positivity : 0 ≤ 4 * α * t)]
    rw [hr2] at hr1
    have hexp1 : r ≤ Real.exp (‖u - y‖ ^ 2 / (4 * α * t)) :=
      hr1.trans (Real.add_one_le_exp _)
    calc r * Real.exp (- ‖u - y‖ ^ 2 / (4 * α * t))
        ≤ Real.exp (‖u - y‖ ^ 2 / (4 * α * t)) * Real.exp (- ‖u - y‖ ^ 2 / (4 * α * t)) :=
          mul_le_mul_of_nonneg_right hexp1 (Real.exp_pos _).le
      _ = 1 := by
          rw [← Real.exp_add]
          have hz : ‖u - y‖ ^ 2 / (4 * α * t) + (- ‖u - y‖ ^ 2 / (4 * α * t)) = 0 := by ring
          rw [hz, Real.exp_zero]
  have hsqrt4 : Real.sqrt (4 * α * t) = 2 * Real.sqrt (α * t) := by
    rw [show 4 * α * t = 4 * (α * t) by ring, Real.sqrt_mul (by norm_num),
      show Real.sqrt 4 = (2 : ℝ) by norm_num]
  have hr_rel : ‖u - y‖ / (2 * α * t) = (Real.sqrt (α * t))⁻¹ * r := by
    simp only [r, hsqrt4]
    have hsq_at : (Real.sqrt (α * t)) ^ 2 = α * t := Real.sq_sqrt (by positivity)
    have hne : Real.sqrt (α * t) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hne, hα.ne', ht.ne']
    rw [hsq_at]
    ring
  calc (gaussKernel q α t (u - y) / (2 * α * t)) * ‖innerSL ℝ (u - y)‖
      ≤ (gaussKernel q α t (u - y) / (2 * α * t)) * ‖u - y‖ :=
        mul_le_mul_of_nonneg_left hnorm_inner
          (div_nonneg (gaussKernel_nonneg hα ht (u - y)) (by positivity))
    _ = (4 * Real.pi * α * t) ^ (-(q : ℝ) / 2) * (Real.sqrt (α * t))⁻¹ *
          (r * Real.exp (- ‖u - y‖ ^ 2 / (4 * α * t))) := by
        unfold gaussKernel
        calc (4 * Real.pi * α * t) ^ (-(q : ℝ) / 2) * Real.exp (- ‖u - y‖ ^ 2 / (4 * α * t)) /
              (2 * α * t) * ‖u - y‖
            = (4 * Real.pi * α * t) ^ (-(q : ℝ) / 2) * (‖u - y‖ / (2 * α * t)) *
                Real.exp (- ‖u - y‖ ^ 2 / (4 * α * t)) := by ring
          _ = (4 * Real.pi * α * t) ^ (-(q : ℝ) / 2) * ((Real.sqrt (α * t))⁻¹ * r) *
                Real.exp (- ‖u - y‖ ^ 2 / (4 * α * t)) := by rw [hr_rel]
          _ = (4 * Real.pi * α * t) ^ (-(q : ℝ) / 2) * (Real.sqrt (α * t))⁻¹ *
                (r * Real.exp (- ‖u - y‖ ^ 2 / (4 * α * t))) := by ring
    _ ≤ (4 * Real.pi * α * t) ^ (-(q : ℝ) / 2) * (Real.sqrt (α * t))⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left hr_exp (by positivity)
    _ = (4 * Real.pi * α * t) ^ (-(q : ℝ) / 2) * (Real.sqrt (α * t))⁻¹ := mul_one _

theorem hasFDerivAt_heatIndicator {q : ℕ} {B : Set (Euc q)} {α t : ℝ}
    (hα : 0 < α) (ht : 0 < t) (hB_fin : volume B < ⊤) (u : Euc q) :
    HasFDerivAt (heatIndicator B α t)
      (∫ y in B, ((- (gaussKernel q α t (u - y) / (2 * α * t)) : ℝ) • innerSL ℝ (u - y))) u := by
  let F : Euc q → Euc q → ℝ := fun x y => gaussKernel q α t (x - y)
  let F' : Euc q → Euc q → Euc q →L[ℝ] ℝ :=
    fun x y => ((- (gaussKernel q α t (x - y) / (2 * α * t)) : ℝ) • innerSL ℝ (x - y))
  let M : ℝ := (4 * Real.pi * α * t) ^ (-(q : ℝ) / 2) * (Real.sqrt (α * t))⁻¹
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ)
    (μ := volume.restrict B) (s := univ) (F := F) (F' := F') (bound := fun _ => M)
    univ_mem ?_ ?_ ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun x => by
      have hc : Continuous (F x) := by
        unfold F gaussKernel
        fun_prop
      exact hc.aestronglyMeasurable
  · exact integrableOn_gaussKernel_sub hα ht u
  · have hc : Continuous (F' u) := by
      have hc1 : Continuous (fun y : Euc q => - (gaussKernel q α t (u - y) / (2 * α * t))) := by
        unfold gaussKernel
        fun_prop
      have hc2 : Continuous (fun y : Euc q => innerSL ℝ (u - y)) :=
        (innerSL ℝ (E := Euc q)).continuous.comp (continuous_const.sub continuous_id)
      exact hc1.smul hc2
    exact hc.aestronglyMeasurable
  · exact ae_of_all _ fun y x _ => norm_fderiv_gaussKernel_sub_le hα ht y x
  · change IntegrableOn (fun _ : Euc q => M) B
    simp [hB_fin]
  · exact ae_of_all _ fun y x _ => hasFDerivAt_gaussKernel_sub hα ht y x

theorem integrable_fderiv_gaussKernel_sub {q : ℕ} {B : Set (Euc q)} {α t : ℝ}
    (hα : 0 < α) (ht : 0 < t) (hB_fin : volume B < ⊤) (u : Euc q) :
    IntegrableOn
      (fun y : Euc q =>
        ((- (gaussKernel q α t (u - y) / (2 * α * t)) : ℝ) • innerSL ℝ (u - y))) B := by
  let F' : Euc q → Euc q →L[ℝ] ℝ :=
    fun y => ((- (gaussKernel q α t (u - y) / (2 * α * t)) : ℝ) • innerSL ℝ (u - y))
  let M : ℝ := (4 * Real.pi * α * t) ^ (-(q : ℝ) / 2) * (Real.sqrt (α * t))⁻¹
  have hc : Continuous F' := by
    have hc1 : Continuous (fun y : Euc q => - (gaussKernel q α t (u - y) / (2 * α * t))) := by
      unfold gaussKernel
      fun_prop
    have hc2 : Continuous (fun y : Euc q => innerSL ℝ (u - y)) :=
      (innerSL ℝ (E := Euc q)).continuous.comp (continuous_const.sub continuous_id)
    exact hc1.smul hc2
  have hconst : IntegrableOn (fun _ : Euc q => M) B := by simp [hB_fin]
  refine hconst.mono' hc.aestronglyMeasurable ?_
  exact ae_of_all _ fun y => norm_fderiv_gaussKernel_sub_le hα ht y u

theorem fderiv_heatIndicator_apply {q : ℕ} {B : Set (Euc q)} {α t : ℝ}
    (hα : 0 < α) (ht : 0 < t) (hB_meas : MeasurableSet B) (hB_fin : volume B < ⊤)
    (u e : Euc q) :
    fderiv ℝ (heatIndicator B α t) u e =
      - (∫ z : Euc q, B.indicator (fun _ => (1 : ℝ)) (u - z) *
          (⟪e, z⟫ / (2 * α * t)) * gaussKernel q α t z) := by
  rw [(hasFDerivAt_heatIndicator hα ht hB_fin u).fderiv]
  have heval : (ContinuousLinearMap.apply ℝ ℝ e : (Euc q →L[ℝ] ℝ) →L[ℝ] ℝ)
      (∫ y in B, ((- (gaussKernel q α t (u - y) / (2 * α * t)) : ℝ) • innerSL ℝ (u - y))) =
      ∫ y in B, (ContinuousLinearMap.apply ℝ ℝ e)
        ((- (gaussKernel q α t (u - y) / (2 * α * t)) : ℝ) • innerSL ℝ (u - y)) :=
    ((ContinuousLinearMap.apply ℝ ℝ e).integral_comp_comm
      (integrable_fderiv_gaussKernel_sub hα ht hB_fin u)).symm
  change (ContinuousLinearMap.apply ℝ ℝ e) _ = _
  rw [heval, ← integral_indicator hB_meas, ← integral_sub_left_eq_self _ volume u, ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  by_cases hz : u - z ∈ B
  · simp only [indicator_of_mem hz, ContinuousLinearMap.apply_apply, sub_sub_cancel]
    simp [real_inner_comm z e]
    ring
  · simp [hz]

theorem norm_fderiv_heatIndicator_le {q : ℕ} {B : Set (Euc q)} {α t : ℝ}
    (hα : 0 < α) (ht : 0 < t) (hB_meas : MeasurableSet B) (hB_fin : volume B < ⊤) (u : Euc q) :
    ‖fderiv ℝ (heatIndicator B α t) u‖ ≤
      (2 : ℝ) ^ ((q : ℝ) / 2) * (Real.sqrt (α * t))⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun e => ?_
  rw [fderiv_heatIndicator_apply hα ht hB_meas hB_fin u e, norm_neg]
  obtain ⟨hdom_int, hdom_le⟩ := integrable_norm_div_mul_gaussKernel (q := q) hα ht
  calc ‖∫ z : Euc q, B.indicator (fun _ => (1 : ℝ)) (u - z) *
          (⟪e, z⟫ / (2 * α * t)) * gaussKernel q α t z‖
      ≤ ∫ z : Euc q, ‖B.indicator (fun _ => (1 : ℝ)) (u - z) *
          (⟪e, z⟫ / (2 * α * t)) * gaussKernel q α t z‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ z : Euc q, ‖e‖ * ((‖z‖ / (2 * α * t)) * gaussKernel q α t z) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
          (hdom_int.const_mul ‖e‖) (ae_of_all _ fun z => ?_)
        dsimp only
        rw [Real.norm_eq_abs]
        by_cases hz : u - z ∈ B
        · simp only [indicator_of_mem hz, one_mul, abs_mul, abs_div,
            abs_of_pos (by positivity : 0 < 2 * α * t),
            abs_of_pos (gaussKernel_pos hα ht z)]
          have hcs : |⟪e, z⟫| ≤ ‖e‖ * ‖z‖ := abs_real_inner_le_norm e z
          calc (|⟪e, z⟫| / (2 * α * t)) * gaussKernel q α t z
              ≤ ((‖e‖ * ‖z‖) / (2 * α * t)) * gaussKernel q α t z :=
                mul_le_mul_of_nonneg_right
                  (div_le_div_of_nonneg_right hcs (by positivity))
                  (gaussKernel_nonneg hα ht z)
            _ = ‖e‖ * ((‖z‖ / (2 * α * t)) * gaussKernel q α t z) := by ring
        · simp only [indicator_of_notMem hz, zero_mul, abs_zero]
          exact mul_nonneg (norm_nonneg e)
            (mul_nonneg (by positivity) (gaussKernel_nonneg hα ht z))
    _ = ‖e‖ * ∫ z : Euc q, (‖z‖ / (2 * α * t)) * gaussKernel q α t z :=
        integral_const_mul _ _
    _ ≤ ‖e‖ * ((2 : ℝ) ^ ((q : ℝ) / 2) * (Real.sqrt (α * t))⁻¹) :=
        mul_le_mul_of_nonneg_left hdom_le (norm_nonneg e)
    _ = (2 : ℝ) ^ ((q : ℝ) / 2) * (Real.sqrt (α * t))⁻¹ * ‖e‖ := by ring

theorem hasFDerivAt_freeResolvent {q : ℕ} {B : Set (Euc q)} {s l : ℝ}
    (hs : 0 < s) (hl : 0 < l) (hB_meas : MeasurableSet B) (hB_fin : volume B < ⊤) (u : Euc q) :
    HasFDerivAt (freeResolvent B s l)
      (∫ t in Ioi (0 : ℝ), Real.exp (-t) • fderiv ℝ (heatIndicator B (s * l ^ 2) t) u) u := by
  set α : ℝ := s * l ^ 2
  have hα : 0 < α := by positivity
  let F : Euc q → ℝ → ℝ := fun x t => Real.exp (-t) * heatIndicator B α t x
  let F' : Euc q → ℝ → Euc q →L[ℝ] ℝ :=
    fun x t => Real.exp (-t) • fderiv ℝ (heatIndicator B α t) x
  let bound : ℝ → ℝ := fun t =>
    Real.exp (-t) * ((2 : ℝ) ^ ((q : ℝ) / 2) * (Real.sqrt (α * t))⁻¹)
  have hfn : freeResolvent B s l = fun x => ∫ t in Ioi (0 : ℝ), F x t := by
    ext x
    exact freeResolvent_eq_integral_heatIndicator hs hl hB_meas x
  rw [hfn]
  have hbound_int : IntegrableOn bound (Ioi (0 : ℝ)) := by
    have h0 : IntegrableOn (fun t : ℝ => t ^ (-(1 : ℝ) / 2) * Real.exp (-t ^ (1 : ℝ))) (Ioi 0) :=
      integrableOn_rpow_mul_exp_neg_rpow (by norm_num : (-1 : ℝ) < -(1 : ℝ) / 2) zero_lt_one
    set C : ℝ := (2 : ℝ) ^ ((q : ℝ) / 2) * (Real.sqrt α)⁻¹
    refine IntegrableOn.congr_fun (Integrable.const_mul h0 C) (fun t ht => ?_) measurableSet_Ioi
    rw [mem_Ioi] at ht
    simp only [bound, C]
    rw [Real.rpow_one, Real.sqrt_mul hα.le, mul_inv,
      show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring, Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow]
    ring
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ)
    (μ := volume.restrict (Ioi (0 : ℝ))) (s := univ) (F := F) (F' := F') (bound := bound)
    univ_mem ?_ ?_ ?_ ?_ hbound_int ?_
  · exact Eventually.of_forall fun x => by
      let Ψ0 : ℝ × Euc q → ℝ := fun ty => Real.exp (-ty.1) * gaussKernel q α ty.1 (x - ty.2)
      have hΨ0_cont : ContinuousOn Ψ0 (Ioi (0 : ℝ) ×ˢ B) := by
        intro ty ⟨hty, _⟩
        rw [mem_Ioi] at hty
        unfold Ψ0 gaussKernel
        refine ContinuousAt.continuousWithinAt ?_
        have hbase_ne : 4 * Real.pi * α * ty.1 ≠ 0 := by positivity
        refine (Real.continuous_exp.continuousAt.comp continuousAt_fst.neg).mul ?_
        refine (ContinuousAt.rpow_const (continuousAt_const.mul continuousAt_fst)
          (Or.inl hbase_ne)).mul ?_
        refine Real.continuous_exp.continuousAt.comp ?_
        exact ((continuousAt_const.sub continuousAt_snd).norm.pow 2 |>.neg).div
          (continuousAt_const.mul continuousAt_fst) (by positivity)
      have hΨ0_aesm : AEStronglyMeasurable Ψ0
          ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict B)) := by
        rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
        exact hΨ0_cont.aestronglyMeasurable (measurableSet_Ioi.prod hB_meas)
      refine hΨ0_aesm.integral_prod_right'.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      simp only [Ψ0, F, heatIndicator, integral_const_mul]
  · have hexp_int : IntegrableOn (fun t : ℝ => Real.exp (-t)) (Ioi (0 : ℝ)) := by
      have h0 := integrableOn_rpow_mul_exp_neg_rpow (by norm_num : (-1 : ℝ) < 0) zero_lt_one
      refine IntegrableOn.congr_fun h0 (fun t _ => ?_) measurableSet_Ioi
      simp
    have hF_meas : AEStronglyMeasurable (F u) (volume.restrict (Ioi (0 : ℝ))) := by
      let Ψ0 : ℝ × Euc q → ℝ := fun ty => Real.exp (-ty.1) * gaussKernel q α ty.1 (u - ty.2)
      have hΨ0_cont : ContinuousOn Ψ0 (Ioi (0 : ℝ) ×ˢ B) := by
        intro ty ⟨hty, _⟩
        rw [mem_Ioi] at hty
        unfold Ψ0 gaussKernel
        refine ContinuousAt.continuousWithinAt ?_
        have hbase_ne : 4 * Real.pi * α * ty.1 ≠ 0 := by positivity
        refine (Real.continuous_exp.continuousAt.comp continuousAt_fst.neg).mul ?_
        refine (ContinuousAt.rpow_const (continuousAt_const.mul continuousAt_fst)
          (Or.inl hbase_ne)).mul ?_
        refine Real.continuous_exp.continuousAt.comp ?_
        exact ((continuousAt_const.sub continuousAt_snd).norm.pow 2 |>.neg).div
          (continuousAt_const.mul continuousAt_fst) (by positivity)
      have hΨ0_aesm : AEStronglyMeasurable Ψ0
          ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict B)) := by
        rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
        exact hΨ0_cont.aestronglyMeasurable (measurableSet_Ioi.prod hB_meas)
      refine hΨ0_aesm.integral_prod_right'.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      simp only [Ψ0, F, heatIndicator, integral_const_mul]
    refine hexp_int.mono' hF_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [mem_Ioi] at ht
    obtain ⟨hh0, hh1⟩ := heatIndicator_bounds hα ht hB_meas u
    simp only [F, Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hh0)]
    calc Real.exp (-t) * heatIndicator B α t u
        ≤ Real.exp (-t) * 1 := mul_le_mul_of_nonneg_left hh1 (Real.exp_pos _).le
      _ = Real.exp (-t) := mul_one _
  · let Ψ1 : ℝ × Euc q → Euc q →L[ℝ] ℝ := fun ty =>
      Real.exp (-ty.1) •
        ((- (gaussKernel q α ty.1 (u - ty.2) / (2 * α * ty.1)) : ℝ) • innerSL ℝ (u - ty.2))
    have hΨ1_cont : ContinuousOn Ψ1 (Ioi (0 : ℝ) ×ˢ B) := by
      intro ty ⟨hty, _⟩
      rw [mem_Ioi] at hty
      unfold Ψ1 gaussKernel
      refine ContinuousAt.continuousWithinAt ?_
      have hbase_ne : 4 * Real.pi * α * ty.1 ≠ 0 := by positivity
      refine (Real.continuous_exp.continuousAt.comp continuousAt_fst.neg).smul ?_
      have hc_coef : ContinuousAt
          (fun p : ℝ × Euc q =>
            - (((4 * Real.pi * α * p.1) ^ (-(q : ℝ) / 2) *
                Real.exp (- ‖u - p.2‖ ^ 2 / (4 * α * p.1))) / (2 * α * p.1))) ty := by
        refine ContinuousAt.neg ?_
        refine (ContinuousAt.mul ?_ ?_).div
          (continuousAt_const.mul continuousAt_fst) (by positivity)
        · exact ContinuousAt.rpow_const (continuousAt_const.mul continuousAt_fst)
            (Or.inl hbase_ne)
        · refine Real.continuous_exp.continuousAt.comp ?_
          exact ((continuousAt_const.sub continuousAt_snd).norm.pow 2 |>.neg).div
            (continuousAt_const.mul continuousAt_fst) (by positivity)
      have hc_clm : ContinuousAt (fun p : ℝ × Euc q => innerSL ℝ (u - p.2)) ty :=
        (innerSL ℝ (E := Euc q)).continuous.continuousAt.comp
          (continuousAt_const.sub continuousAt_snd)
      exact hc_coef.smul hc_clm
    have hΨ1_aesm : AEStronglyMeasurable Ψ1
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict B)) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact hΨ1_cont.aestronglyMeasurable (measurableSet_Ioi.prod hB_meas)
    refine hΨ1_aesm.integral_prod_right'.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [mem_Ioi] at ht
    simp only [Ψ1, F', integral_smul, (hasFDerivAt_heatIndicator hα ht hB_fin u).fderiv]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht x _
    rw [mem_Ioi] at ht
    simp only [F', bound, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (norm_fderiv_heatIndicator_le hα ht hB_meas hB_fin x)
      (Real.exp_pos _).le
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht x _
    rw [mem_Ioi] at ht
    have hd := (hasFDerivAt_heatIndicator hα ht hB_fin x).const_mul (Real.exp (-t))
    simpa only [F, F', (hasFDerivAt_heatIndicator hα ht hB_fin x).fderiv] using hd

theorem differentiable_freeResolvent {q : ℕ} {B : Set (Euc q)} {s l : ℝ}
    (hs : 0 < s) (hl : 0 < l) (hB_meas : MeasurableSet B) (hB_fin : volume B < ⊤) :
    Differentiable ℝ (freeResolvent B s l) :=
  fun u => (hasFDerivAt_freeResolvent hs hl hB_meas hB_fin u).differentiableAt

theorem integrableOn_fderiv_freeResolvent_integrand {q : ℕ} {B : Set (Euc q)} {s l : ℝ}
    (hs : 0 < s) (hl : 0 < l) (hB_meas : MeasurableSet B) (hB_fin : volume B < ⊤) (u : Euc q) :
    IntegrableOn
      (fun t : ℝ => Real.exp (-t) • fderiv ℝ (heatIndicator B (s * l ^ 2) t) u) (Ioi 0) := by
  set α : ℝ := s * l ^ 2
  have hα : 0 < α := by positivity
  let bound : ℝ → ℝ := fun t =>
    Real.exp (-t) * ((2 : ℝ) ^ ((q : ℝ) / 2) * (Real.sqrt (α * t))⁻¹)
  have hbound_int : IntegrableOn bound (Ioi (0 : ℝ)) := by
    have h0 : IntegrableOn (fun t : ℝ => t ^ (-(1 : ℝ) / 2) * Real.exp (-t ^ (1 : ℝ))) (Ioi 0) :=
      integrableOn_rpow_mul_exp_neg_rpow (by norm_num : (-1 : ℝ) < -(1 : ℝ) / 2) zero_lt_one
    set C : ℝ := (2 : ℝ) ^ ((q : ℝ) / 2) * (Real.sqrt α)⁻¹
    refine IntegrableOn.congr_fun (Integrable.const_mul h0 C) (fun t ht => ?_) measurableSet_Ioi
    rw [mem_Ioi] at ht
    simp only [bound, C]
    rw [Real.rpow_one, Real.sqrt_mul hα.le, mul_inv,
      show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring, Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow]
    ring
  let Ψ1 : ℝ × Euc q → Euc q →L[ℝ] ℝ := fun ty =>
    Real.exp (-ty.1) •
      ((- (gaussKernel q α ty.1 (u - ty.2) / (2 * α * ty.1)) : ℝ) • innerSL ℝ (u - ty.2))
  have hΨ1_cont : ContinuousOn Ψ1 (Ioi (0 : ℝ) ×ˢ B) := by
    intro ty ⟨hty, _⟩
    rw [mem_Ioi] at hty
    unfold Ψ1 gaussKernel
    refine ContinuousAt.continuousWithinAt ?_
    have hbase_ne : 4 * Real.pi * α * ty.1 ≠ 0 := by positivity
    refine (Real.continuous_exp.continuousAt.comp continuousAt_fst.neg).smul ?_
    have hc_coef : ContinuousAt
        (fun p : ℝ × Euc q =>
          - (((4 * Real.pi * α * p.1) ^ (-(q : ℝ) / 2) *
              Real.exp (- ‖u - p.2‖ ^ 2 / (4 * α * p.1))) / (2 * α * p.1))) ty := by
      refine ContinuousAt.neg ?_
      refine (ContinuousAt.mul ?_ ?_).div
        (continuousAt_const.mul continuousAt_fst) (by positivity)
      · exact ContinuousAt.rpow_const (continuousAt_const.mul continuousAt_fst)
          (Or.inl hbase_ne)
      · refine Real.continuous_exp.continuousAt.comp ?_
        exact ((continuousAt_const.sub continuousAt_snd).norm.pow 2 |>.neg).div
          (continuousAt_const.mul continuousAt_fst) (by positivity)
    have hc_clm : ContinuousAt (fun p : ℝ × Euc q => innerSL ℝ (u - p.2)) ty :=
      (innerSL ℝ (E := Euc q)).continuous.continuousAt.comp
        (continuousAt_const.sub continuousAt_snd)
    exact hc_coef.smul hc_clm
  have hΨ1_aesm : AEStronglyMeasurable Ψ1
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict B)) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hΨ1_cont.aestronglyMeasurable (measurableSet_Ioi.prod hB_meas)
  have haesm : AEStronglyMeasurable
      (fun t : ℝ => Real.exp (-t) • fderiv ℝ (heatIndicator B α t) u)
      (volume.restrict (Ioi (0 : ℝ))) := by
    refine hΨ1_aesm.integral_prod_right'.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [mem_Ioi] at ht
    simp only [Ψ1, integral_smul, (hasFDerivAt_heatIndicator hα ht hB_fin u).fderiv]
  refine hbound_int.mono' haesm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [mem_Ioi] at ht
  simp only [bound, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_left (norm_fderiv_heatIndicator_le hα ht hB_meas hB_fin u)
    (Real.exp_pos _).le

theorem norm_fderiv_freeResolvent_le {q : ℕ} {B : Set (Euc q)} {s l : ℝ}
    (hs : 0 < s) (hl : 0 < l) (hB_meas : MeasurableSet B) (hB_fin : volume B < ⊤) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u : Euc q, ‖fderiv ℝ (freeResolvent B s l) u‖ ≤ M := by
  set α : ℝ := s * l ^ 2
  have hα : 0 < α := by positivity
  let bound : ℝ → ℝ := fun t =>
    Real.exp (-t) * ((2 : ℝ) ^ ((q : ℝ) / 2) * (Real.sqrt (α * t))⁻¹)
  have hbound_int : IntegrableOn bound (Ioi (0 : ℝ)) := by
    have h0 : IntegrableOn (fun t : ℝ => t ^ (-(1 : ℝ) / 2) * Real.exp (-t ^ (1 : ℝ))) (Ioi 0) :=
      integrableOn_rpow_mul_exp_neg_rpow (by norm_num : (-1 : ℝ) < -(1 : ℝ) / 2) zero_lt_one
    set C : ℝ := (2 : ℝ) ^ ((q : ℝ) / 2) * (Real.sqrt α)⁻¹
    refine IntegrableOn.congr_fun (Integrable.const_mul h0 C) (fun t ht => ?_) measurableSet_Ioi
    rw [mem_Ioi] at ht
    simp only [bound, C]
    rw [Real.rpow_one, Real.sqrt_mul hα.le, mul_inv,
      show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring, Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow]
    ring
  refine ⟨∫ t in Ioi (0 : ℝ), bound t, ?_, fun u => ?_⟩
  · refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [mem_Ioi] at ht
    simp only [bound]
    positivity
  · rw [(hasFDerivAt_freeResolvent hs hl hB_meas hB_fin u).fderiv]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine integral_mono_ae
      (integrableOn_fderiv_freeResolvent_integrand hs hl hB_meas hB_fin u).norm hbound_int ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [mem_Ioi] at ht
    simp only [bound, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (norm_fderiv_heatIndicator_le hα ht hB_meas hB_fin u)
      (Real.exp_pos _).le

/-- Directional score derivative identity of Lemma B4.1:
`l √s ∂_e w(u) = - E[1_B(u - Z) H_e]` at every `u ∈ ℝ^q` and along every vector `e ∈ ℝ^q`. -/
theorem freeResolvent_score_deriv {q : ℕ} {B : Set (Euc q)} {s l : ℝ}
    (hs : 0 < s) (hl : 0 < l) (hB_meas : MeasurableSet B) (hB_fin : volume B < ⊤)
    (u e : Euc q) :
    l * Real.sqrt s * fderiv ℝ (freeResolvent B s l) u e =
      - (∫ p, shiftedIndicator B u p * scoreVar s l e p * mixDensity q s l p
          ∂(mixBaseMeasure q)) := by
  set α : ℝ := s * l ^ 2
  have hα : 0 < α := by positivity
  rw [(hasFDerivAt_freeResolvent hs hl hB_meas hB_fin u).fderiv]
  have hint_t : IntegrableOn
      (fun t : ℝ => Real.exp (-t) • fderiv ℝ (heatIndicator B α t) u) (Ioi 0) :=
    integrableOn_fderiv_freeResolvent_integrand hs hl hB_meas hB_fin u
  have heval : (ContinuousLinearMap.apply ℝ ℝ e : (Euc q →L[ℝ] ℝ) →L[ℝ] ℝ)
      (∫ t in Ioi (0 : ℝ), Real.exp (-t) • fderiv ℝ (heatIndicator B α t) u) =
      ∫ t in Ioi (0 : ℝ), (ContinuousLinearMap.apply ℝ ℝ e)
        (Real.exp (-t) • fderiv ℝ (heatIndicator B α t) u) :=
    ((ContinuousLinearMap.apply ℝ ℝ e).integral_comp_comm hint_t).symm
  change l * Real.sqrt s * ((ContinuousLinearMap.apply ℝ ℝ e) _) = _
  rw [heval, ← integral_const_mul]
  unfold mixBaseMeasure
  rw [integral_prod _ (integrable_shiftedIndicator_scoreVar_mixDensity hs hl hB_meas u e),
    ← integral_neg]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  rw [mem_Ioi] at ht
  have happ : (ContinuousLinearMap.apply ℝ ℝ e)
      (Real.exp (-t) • fderiv ℝ (heatIndicator B α t) u) =
      Real.exp (-t) * fderiv ℝ (heatIndicator B α t) u e := by simp
  rw [happ, fderiv_heatIndicator_apply hα ht hB_meas hB_fin u e]
  have hpull : l * Real.sqrt s *
      (Real.exp (-t) *
        - (∫ z : Euc q, B.indicator (fun _ => (1 : ℝ)) (u - z) *
            (⟪e, z⟫ / (2 * α * t)) * gaussKernel q α t z)) =
      - ((l * Real.sqrt s * Real.exp (-t)) *
          ∫ z : Euc q, B.indicator (fun _ => (1 : ℝ)) (u - z) *
            (⟪e, z⟫ / (2 * α * t)) * gaussKernel q α t z) := by ring
  rw [hpull, ← integral_const_mul]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  unfold shiftedIndicator scoreVar mixDensity
  dsimp only
  have hrel : (l * Real.sqrt s) * (⟪e, z⟫ / (2 * α * t)) =
      ⟪e, z⟫ / (2 * l * Real.sqrt s * t) := by
    simp only [α]
    have hs_sq : (Real.sqrt s) ^ 2 = s := Real.sq_sqrt hs.le
    have h1 : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
    field_simp [hl.ne', h1.ne', hs.ne', ht.ne']
    rw [hs_sq]
    ring
  calc l * Real.sqrt s * Real.exp (-t) *
        (B.indicator (fun _ => (1 : ℝ)) (u - z) * (⟪e, z⟫ / (2 * α * t)) * gaussKernel q α t z)
      = B.indicator (fun _ => (1 : ℝ)) (u - z) *
          ((l * Real.sqrt s) * (⟪e, z⟫ / (2 * α * t))) *
          (Real.exp (-t) * gaussKernel q α t z) := by ring
    _ = B.indicator (fun _ => (1 : ℝ)) (u - z) *
          (⟪e, z⟫ / (2 * l * Real.sqrt s * t)) *
          (Real.exp (-t) * gaussKernel q (s * l ^ 2) t z) := by rw [hrel]

theorem aestronglyMeasurable_pd_of_differentiable {q : ℕ} {w : Euc q → ℝ}
    (hw : Differentiable ℝ w) (i : Fin q) (μ : Measure (Euc q)) :
    AEStronglyMeasurable (pd i w) μ := by
  let ei : Euc q := EuclideanSpace.single i (1 : ℝ)
  let gn : ℕ → Euc q → ℝ := fun n u =>
    ((n : ℝ) + 1) * (w (u + ((n : ℝ) + 1)⁻¹ • ei) - w u)
  have hgn_meas : ∀ n : ℕ, AEStronglyMeasurable (gn n) μ := fun n => by
    have hcont : Continuous (gn n) :=
      continuous_const.mul
        ((hw.continuous.comp (continuous_id.add continuous_const)).sub hw.continuous)
    exact hcont.aestronglyMeasurable
  refine aestronglyMeasurable_of_tendsto_ae atTop hgn_meas (ae_of_all _ fun u => ?_)
  have hd : HasDerivAt (fun r : ℝ => w (u + r • ei)) (pd i w u) 0 := by
    have h1 : HasDerivAt (fun r : ℝ => u + r • ei) ei 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ei).const_add u
    have hu0 : u + (0 : ℝ) • ei = u := by simp
    have h2 : HasFDerivAt w (fderiv ℝ w u) (u + (0 : ℝ) • ei) := by
      rw [hu0]
      exact (hw u).hasFDerivAt
    simpa [Function.comp_def, pd] using h2.comp_hasDerivAt (0 : ℝ) h1
  have hslope := hd.tendsto_slope_zero_right
  have hinv_pos : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n => mem_Ioi.mpr (by positivity)⟩
    exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hcomp := hslope.comp hinv_pos
  refine hcomp.congr fun n => ?_
  simp [gn]

/-! ## 3. Real-analysis proof of the weak resolvent equation `(1 - s l² Δ) w = 1_B` -/

theorem hasCompactSupport_finsetSum {ι α β : Type*} [TopologicalSpace α] [AddCommMonoid β]
    (s : Finset ι) (f : ι → α → β) (hf : ∀ i ∈ s, HasCompactSupport (f i)) :
    HasCompactSupport (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact (HasCompactSupport.zero : HasCompactSupport (0 : α → β))
  | @insert a s ha ih =>
      have h1 : HasCompactSupport (f a) := hf a (Finset.mem_insert_self a s)
      have h2 : HasCompactSupport (fun x => ∑ i ∈ s, f i x) :=
        ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have hsum : (fun x => ∑ i ∈ insert a s, f i x) =
          fun x => f a x + ∑ i ∈ s, f i x := by
        ext x
        exact Finset.sum_insert ha
      rw [hsum]
      exact h1.add h2

theorem pd_mem_testFunctions {q : ℕ} {B : Set (Euc q)} {φ : Euc q → ℝ}
    (hφ : φ ∈ testFunctions B) (i : Fin q) :
    pd i φ ∈ testFunctions B := by
  refine ⟨?_, hasCompactSupport_pd_of_testFunctions hφ i, ?_⟩
  · unfold pd
    have h1 : ContDiff ℝ (∞ : WithTop ℕ∞) (fderiv ℝ φ) := hφ.1.fderiv_right (by simp)
    exact h1.clm_apply contDiff_const
  · calc tsupport (pd i φ)
        ⊆ tsupport (fderiv ℝ φ) := by
          refine closure_mono fun x hx => ?_
          simp only [Function.mem_support, pd] at hx ⊢
          intro hf0
          exact hx (by rw [hf0]; simp)
      _ ⊆ tsupport φ := tsupport_fderiv_subset ℝ
      _ ⊆ B := hφ.2.2

theorem exists_lipschitz_and_bound_of_testFunctions {q : ℕ} {B : Set (Euc q)} {φ : Euc q → ℝ}
    (hφ : φ ∈ testFunctions B) :
    ∃ M L : ℝ, 0 ≤ M ∧ 0 ≤ L ∧ (∀ x : Euc q, |φ x| ≤ M) ∧
      ∀ x y : Euc q, |φ x - φ y| ≤ L * ‖x - y‖ := by
  obtain ⟨M0, hM0⟩ := hφ.2.1.exists_bound_of_continuousOn hφ.1.continuous.continuousOn
  set M : ℝ := max M0 0
  have hM_bound : ∀ x : Euc q, |φ x| ≤ M := fun x => by
    by_cases hx : x ∈ tsupport φ
    · have h0 : ‖φ x‖ ≤ M0 := hM0 x hx
      rw [Real.norm_eq_abs] at h0
      exact h0.trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]
      exact le_max_right _ _
  have hdf_cont : Continuous (fderiv ℝ φ) := hφ.1.continuous_fderiv (by simp)
  have hdf_cpt : IsCompact (tsupport (fderiv ℝ φ)) :=
    IsCompact.of_isClosed_subset hφ.2.1 (isClosed_tsupport _) (tsupport_fderiv_subset ℝ)
  obtain ⟨L0, hL0⟩ := hdf_cpt.exists_bound_of_continuousOn hdf_cont.continuousOn
  set L : ℝ := max L0 0
  have hL_fderiv : ∀ x : Euc q, ‖fderiv ℝ φ x‖ ≤ L := fun x => by
    by_cases hx : x ∈ tsupport (fderiv ℝ φ)
    · exact (hL0 x hx).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
      exact le_max_right _ _
  refine ⟨M, L, le_max_right _ _, le_max_right _ _, hM_bound, fun x y => ?_⟩
  have hmvt := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun z _ => (hφ.1.differentiable (by simp)) z)
    (fun z _ => hL_fderiv z) (mem_univ y) (mem_univ x)
  rwa [Real.norm_eq_abs] at hmvt

/-- Pointwise heat equation for `gaussKernel q α t (u - y)`:
`∂_t p_α(t, u - y) = (-(q / (2 t)) + ‖u - y‖² / (4 α t²)) p_α(t, u - y)`. -/
theorem hasDerivAt_gaussKernel_time {q : ℕ} {α t : ℝ} (hα : 0 < α) (ht : 0 < t)
    (y u : Euc q) :
    HasDerivAt (fun τ : ℝ => gaussKernel q α τ (u - y))
      ((-(q : ℝ) / (2 * t) + ‖u - y‖ ^ 2 / (4 * α * t ^ 2)) * gaussKernel q α t (u - y)) t := by
  have hbase_pos : 0 < 4 * Real.pi * α * t := by positivity
  have h1 : HasDerivAt (fun τ : ℝ => 4 * Real.pi * α * τ) (4 * Real.pi * α) t := by
    simpa using (hasDerivAt_id t).const_mul (4 * Real.pi * α)
  have h2 : HasDerivAt (fun τ : ℝ => (4 * Real.pi * α * τ) ^ (-(q : ℝ) / 2))
      ((4 * Real.pi * α) * ((-(q : ℝ) / 2) * (4 * Real.pi * α * t) ^ (-(q : ℝ) / 2 - 1))) t := by
    convert h1.rpow_const (Or.inl hbase_pos.ne') using 1
    ring
  have h3 : HasDerivAt (fun τ : ℝ => - ‖u - y‖ ^ 2 / (4 * α * τ))
      (‖u - y‖ ^ 2 / (4 * α * t ^ 2)) t := by
    have hfn : (fun τ : ℝ => - ‖u - y‖ ^ 2 / (4 * α * τ)) =
        fun τ : ℝ => (- ‖u - y‖ ^ 2 / (4 * α)) * τ⁻¹ := by
      ext τ; ring
    rw [hfn]
    convert (hasDerivAt_inv ht.ne').const_mul (- ‖u - y‖ ^ 2 / (4 * α)) using 1
    field_simp [hα.ne', ht.ne']
  have h4 := h2.mul h3.exp
  have hfn2 : ((fun τ : ℝ => (4 * Real.pi * α * τ) ^ (-(q : ℝ) / 2)) *
      fun τ : ℝ => Real.exp (- ‖u - y‖ ^ 2 / (4 * α * τ))) =
      fun τ : ℝ => gaussKernel q α τ (u - y) := rfl
  rw [hfn2] at h4
  refine h4.congr_deriv ?_
  unfold gaussKernel
  have hrpow_sub : (4 * Real.pi * α * t) ^ (-(q : ℝ) / 2 - 1) =
      (4 * Real.pi * α * t) ^ (-(q : ℝ) / 2) * (4 * Real.pi * α * t)⁻¹ := by
    rw [Real.rpow_sub hbase_pos, Real.rpow_one, div_eq_mul_inv]
  rw [hrpow_sub]
  field_simp [Real.pi_pos.ne', hα.ne', ht.ne']

theorem laplacian_gaussKernel_sub {q : ℕ} {α t : ℝ} (hα : 0 < α) (ht : 0 < t)
    (y u : Euc q) :
    α * (∑ i : Fin q, pd i (pd i (fun x : Euc q => gaussKernel q α t (x - y))) u) =
      (-(q : ℝ) / (2 * t) + ‖u - y‖ ^ 2 / (4 * α * t ^ 2)) * gaussKernel q α t (u - y) := by
  have hx_single : ∀ (i : Fin q) (z : Euc q),
      ⟪z, EuclideanSpace.single i (1 : ℝ)⟫ = z i := fun i z => by
    simp [PiLp.inner_apply]
  have hpd1 : ∀ i : Fin q, ∀ x : Euc q,
      pd i (fun z : Euc q => gaussKernel q α t (z - y)) x =
        - ((x i - y i) / (2 * α * t)) * gaussKernel q α t (x - y) := by
    intro i x
    unfold pd
    rw [(hasFDerivAt_gaussKernel_sub hα ht y x).fderiv]
    simp [hx_single]
    ring
  have hpd2 : ∀ i : Fin q,
      pd i (pd i (fun x : Euc q => gaussKernel q α t (x - y))) u =
        (- (1 / (2 * α * t)) + (u i - y i) ^ 2 / (4 * α ^ 2 * t ^ 2)) *
          gaussKernel q α t (u - y) := by
    intro i
    have hfn : pd i (fun z : Euc q => gaussKernel q α t (z - y)) =
        fun x : Euc q => (- ((x i - y i) / (2 * α * t))) * gaussKernel q α t (x - y) := by
      ext x; rw [hpd1 i x]
    rw [hfn]
    unfold pd
    let ei : Euc q := EuclideanSpace.single i (1 : ℝ)
    have hcoord : HasFDerivAt (fun x : Euc q => - ((x i - y i) / (2 * α * t)))
        ((- (2 * α * t)⁻¹ : ℝ) • innerSL ℝ ei) u := by
      have hc_eq : (fun x : Euc q => - ((x i - y i) / (2 * α * t))) =
          fun x : Euc q => (- (2 * α * t)⁻¹) * ⟪ei, x - y⟫ := by
        ext x
        have hi : ⟪ei, x - y⟫ = x i - y i := by
          simp [ei, PiLp.inner_apply]
        rw [hi]
        ring
      rw [hc_eq]
      have hsub : HasFDerivAt (fun x : Euc q => x - y) (ContinuousLinearMap.id ℝ (Euc q)) u :=
        (hasFDerivAt_id u).sub_const y
      have hin : HasFDerivAt (fun x : Euc q => ⟪ei, x - y⟫) (innerSL ℝ ei) u := by
        have hcomp := (innerSL ℝ ei).hasFDerivAt.comp u hsub
        change HasFDerivAt (fun x : Euc q => ⟪ei, x - y⟫)
          ((innerSL ℝ ei).comp (ContinuousLinearMap.id ℝ (Euc q))) u at hcomp
        exact hcomp.congr_fderiv (by ext h; simp)
      exact hin.const_mul (- (2 * α * t)⁻¹)
    have hprod := hcoord.mul (hasFDerivAt_gaussKernel_sub hα ht y u)
    have hfn_mul : ((fun x : Euc q => - ((x i - y i) / (2 * α * t))) *
        fun x : Euc q => gaussKernel q α t (x - y)) =
        fun x : Euc q => - ((x i - y i) / (2 * α * t)) * gaussKernel q α t (x - y) := rfl
    rw [hfn_mul] at hprod
    rw [hprod.fderiv]
    have hei : ⟪ei, ei⟫ = (1 : ℝ) := by
      simp [ei]
    have happ : ((- ((u i - y i) / (2 * α * t))) •
          ((- (gaussKernel q α t (u - y) / (2 * α * t)) : ℝ) • innerSL ℝ (u - y)) +
        gaussKernel q α t (u - y) • ((- (2 * α * t)⁻¹ : ℝ) • innerSL ℝ ei)) ei =
        (- ((u i - y i) / (2 * α * t))) *
          ((- (gaussKernel q α t (u - y) / (2 * α * t))) * (u i - y i)) +
        gaussKernel q α t (u - y) * ((- (2 * α * t)⁻¹) * 1) := by
      simp [ei, hx_single]
    change _ = _
    rw [show EuclideanSpace.single i (1 : ℝ) = ei from rfl, happ]
    field_simp [hα.ne', ht.ne']
    ring
  simp_rw [hpd2, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul, ← Finset.sum_div]
  have hnorm_sum : ∑ i : Fin q, (u i - y i) ^ 2 = ‖u - y‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Real.norm_eq_abs, sq_abs]
  rw [hnorm_sum]
  field_simp [hα.ne', ht.ne']

/-- Fundamental heat-resolvent identity at a single basepoint `y ∈ ℝ^q`:
for `φ ∈ C_c^∞(B)` and `α > 0`,
`∫_{t > 0} exp(-t) (∫_{u} p_α(t, u - y) (φ(u) - α Δφ(u)) du) dt = φ(y)`. -/
theorem integral_heat_resolvent_pointwise {q : ℕ} {B : Set (Euc q)} {α : ℝ}
    (hα : 0 < α) {φ : Euc q → ℝ} (hφ : φ ∈ testFunctions B) (y : Euc q) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-t) *
        (∫ u : Euc q, gaussKernel q α t (u - y) *
          (φ u - α * ∑ i : Fin q, pd i (pd i φ) u)) =
      φ y := by
  obtain ⟨M, L, hM_nn, hL_nn, hM_bd, hL_lip⟩ := exists_lipschitz_and_bound_of_testFunctions hφ
  let g : ℝ → ℝ := fun t =>
    if 0 < t then ∫ u : Euc q, gaussKernel q α t (u - y) * φ u else φ y
  let g' : ℝ → ℝ := fun t =>
    α * ∫ u : Euc q, gaussKernel q α t (u - y) * (∑ i : Fin q, pd i (pd i φ) u)
  have hg_pos : ∀ {t : ℝ}, 0 < t → g t = ∫ u : Euc q, gaussKernel q α t (u - y) * φ u := by
    intro t ht
    dsimp only [g]
    exact ite_eq_left_iff.mpr fun h => (h ht).elim
  have hφ_int : Integrable φ := hφ.1.continuous.integrable_of_hasCompactSupport hφ.2.1
  have hlap_cont : Continuous (fun u : Euc q => ∑ i : Fin q, pd i (pd i φ) u) :=
    continuous_finsetSum _ fun i _ =>
      continuous_pd_of_testFunctions (pd_mem_testFunctions hφ i) i
  have hlap_cpt : HasCompactSupport (fun u : Euc q => ∑ i : Fin q, pd i (pd i φ) u) :=
    hasCompactSupport_finsetSum Finset.univ (fun i u => pd i (pd i φ) u) fun i _ =>
      (pd_mem_testFunctions (pd_mem_testFunctions hφ i) i).2.1
  have hlap_int : Integrable (fun u : Euc q => ∑ i : Fin q, pd i (pd i φ) u) :=
    hlap_cont.integrable_of_hasCompactSupport hlap_cpt
  -- 1. Continuity of `g` at `0⁺` via Lipschitz bound on `φ`
  have hg_tendsto_zero : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 (φ y)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hc2 : Tendsto
        (fun t : ℝ => L * 2 * α * (2 : ℝ) ^ ((q : ℝ) / 2) * Real.sqrt (t / α))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => Real.sqrt (t / α)) (𝓝 (0 : ℝ))
          (𝓝 (Real.sqrt ((0 : ℝ) / α))) :=
        Real.continuous_sqrt.continuousAt.tendsto.comp (tendsto_id.div_const α)
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds h1).const_mul
        (L * 2 * α * (2 : ℝ) ^ ((q : ℝ) / 2))
    have h_ev_lt : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        L * 2 * α * (2 : ℝ) ^ ((q : ℝ) / 2) * Real.sqrt (t / α) < ε :=
      (tendsto_order.mp hc2).2 ε hε
    have hδ : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        t > 0 ∧ L * (2 * α * t) * ((2 : ℝ) ^ ((q : ℝ) / 2) * (Real.sqrt (α * t))⁻¹) < ε := by
      filter_upwards [self_mem_nhdsWithin, h_ev_lt] with t ht hlt
      rw [mem_Ioi] at ht
      refine ⟨ht, ?_⟩
      have h_eq : L * (2 * α * t) * ((2 : ℝ) ^ ((q : ℝ) / 2) * (Real.sqrt (α * t))⁻¹) =
          L * 2 * α * (2 : ℝ) ^ ((q : ℝ) / 2) * Real.sqrt (t / α) := by
        rw [Real.sqrt_mul hα.le, Real.sqrt_div ht.le, mul_inv]
        have hrt_sq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht.le
        have hrt_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
        have hra_ne : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
        field_simp [hrt_ne, hra_ne]
        nlinarith [hrt_sq]
      rwa [h_eq]
    filter_upwards [hδ] with t ⟨ht, hlt⟩
    rw [Real.dist_eq, hg_pos ht]
    have hnorm1 : φ y = ∫ u : Euc q, gaussKernel q α t (u - y) * φ y := by
      rw [integral_mul_const, integral_sub_right_eq_self (fun a => gaussKernel q α t a) y,
        integral_gaussKernel hα ht, one_mul]
    have hgu_int : Integrable (fun u : Euc q => gaussKernel q α t (u - y) * φ u) := by
      refine (((integrable_gaussKernel hα ht).comp_sub_right y).mul_const M).mono' ?_ ?_
      · exact (((integrable_gaussKernel hα ht).comp_sub_right y).aestronglyMeasurable).mul
          hφ.1.continuous.aestronglyMeasurable
      · filter_upwards with u
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussKernel_pos hα ht (u - y))]
        exact mul_le_mul_of_nonneg_left (hM_bd u) (gaussKernel_nonneg hα ht (u - y))
    have hgy_int : Integrable (fun u : Euc q => gaussKernel q α t (u - y) * φ y) :=
      ((integrable_gaussKernel hα ht).comp_sub_right y).mul_const (φ y)
    rw [hnorm1, ← integral_sub hgu_int hgy_int, ← Real.norm_eq_abs]
    obtain ⟨hnorm_int, hnorm_le⟩ := integrable_norm_div_mul_gaussKernel (q := q) hα ht
    have hdom : Integrable (fun u : Euc q =>
        L * (2 * α * t) * ((‖u - y‖ / (2 * α * t)) * gaussKernel q α t (u - y))) :=
      (hnorm_int.comp_sub_right y).const_mul (L * (2 * α * t))
    calc ‖∫ u : Euc q, (gaussKernel q α t (u - y) * φ u - gaussKernel q α t (u - y) * φ y)‖
        ≤ ∫ u : Euc q, ‖gaussKernel q α t (u - y) * φ u - gaussKernel q α t (u - y) * φ y‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ u : Euc q,
            L * (2 * α * t) * ((‖u - y‖ / (2 * α * t)) * gaussKernel q α t (u - y)) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hdom
            (ae_of_all _ fun u => ?_)
          dsimp only
          rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_pos (gaussKernel_pos hα ht (u - y))]
          calc gaussKernel q α t (u - y) * |φ u - φ y|
              ≤ gaussKernel q α t (u - y) * (L * ‖u - y‖) :=
                mul_le_mul_of_nonneg_left (hL_lip u y) (gaussKernel_nonneg hα ht (u - y))
            _ = L * (2 * α * t) * ((‖u - y‖ / (2 * α * t)) * gaussKernel q α t (u - y)) := by
                field_simp [hα.ne', ht.ne']
      _ = L * (2 * α * t) *
            ∫ z : Euc q, (‖z‖ / (2 * α * t)) * gaussKernel q α t z := by
          rw [integral_const_mul, integral_sub_right_eq_self
            (fun z : Euc q => (‖z‖ / (2 * α * t)) * gaussKernel q α t z) y]
      _ ≤ L * (2 * α * t) * ((2 : ℝ) ^ ((q : ℝ) / 2) * (Real.sqrt (α * t))⁻¹) :=
          mul_le_mul_of_nonneg_left hnorm_le (by positivity)
      _ < ε := hlt
  -- 2. Differentiability `HasDerivAt g (g' t₀) t₀` for all `t₀ > 0` via heat equation + IBP
  have hg_deriv : ∀ t₀ ∈ Ioi (0 : ℝ), HasDerivAt g (g' t₀) t₀ := by
    intro t₀ ht₀
    rw [mem_Ioi] at ht₀
    let s_nhd : Set ℝ := Ioo (t₀ / 2) (2 * t₀)
    have hs_nhd : s_nhd ∈ 𝓝 t₀ := Ioo_mem_nhds (by linarith) (by linarith)
    let distSq : Euc q → ℝ := fun u => ‖u - y‖ ^ 2
    have hdistSq_cont : Continuous distSq :=
      ((continuous_id.sub (continuous_const : Continuous fun _ : Euc q => y)).norm.pow 2)
    obtain ⟨R, hR⟩ := hφ.2.1.exists_bound_of_continuousOn hdistSq_cont.continuousOn
    set R_pos : ℝ := max R 0
    let C_dom : ℝ := ((q : ℝ) / t₀ + R_pos / (α * t₀ ^ 2)) *
      (4 * Real.pi * α * (t₀ / 2)) ^ (-(q : ℝ) / 2) * M
    let bound_u : Euc q → ℝ := (tsupport φ).indicator (fun _ => C_dom)
    have hconst_supp : IntegrableOn (fun _ : Euc q => C_dom) (tsupport φ) := by
      simp [hφ.2.1.measure_lt_top]
    have hbound_u_int : Integrable bound_u :=
      hconst_supp.integrable_indicator (isClosed_tsupport _).measurableSet
    let Ft : ℝ → Euc q → ℝ := fun t u => gaussKernel q α t (u - y) * φ u
    let Ft' : ℝ → Euc q → ℝ := fun t u =>
      ((-(q : ℝ) / (2 * t) + ‖u - y‖ ^ 2 / (4 * α * t ^ 2)) * gaussKernel q α t (u - y)) * φ u
    have hparam := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
      (F := Ft) (F' := Ft') (bound := bound_u) hs_nhd
      (by
        filter_upwards [hs_nhd] with t ht
        have ht_pos : 0 < t := by linarith [ht.1]
        have hc : Continuous (Ft t) := by
          unfold Ft gaussKernel
          exact (by fun_prop : Continuous fun u : Euc q =>
            (4 * Real.pi * α * t) ^ (-(q : ℝ) / 2) *
              Real.exp (- ‖u - y‖ ^ 2 / (4 * α * t))).mul hφ.1.continuous
        exact hc.aestronglyMeasurable)
      (by
        refine (((integrable_gaussKernel hα ht₀).comp_sub_right y).mul_const M).mono' ?_ ?_
        · exact (((integrable_gaussKernel hα ht₀).comp_sub_right y).aestronglyMeasurable).mul
            hφ.1.continuous.aestronglyMeasurable
        · filter_upwards with u
          simp only [Ft, Real.norm_eq_abs, abs_mul,
            abs_of_pos (gaussKernel_pos hα ht₀ (u - y))]
          exact mul_le_mul_of_nonneg_left (hM_bd u) (gaussKernel_nonneg hα ht₀ (u - y)))
      (by
        have hc : Continuous (Ft' t₀) := by
          unfold Ft' gaussKernel
          exact (by fun_prop : Continuous fun u : Euc q =>
            ((-(q : ℝ) / (2 * t₀) + ‖u - y‖ ^ 2 / (4 * α * t₀ ^ 2)) *
              ((4 * Real.pi * α * t₀) ^ (-(q : ℝ) / 2) *
                Real.exp (- ‖u - y‖ ^ 2 / (4 * α * t₀))))).mul hφ.1.continuous
        exact hc.aestronglyMeasurable)
      (ae_of_all _ fun u t ht => by
        have ht1 : t₀ / 2 < t := ht.1
        have ht_pos : 0 < t := by linarith
        by_cases hu : u ∈ tsupport φ
        · simp only [bound_u, indicator_of_mem hu, Ft', Real.norm_eq_abs, abs_mul,
            abs_of_pos (gaussKernel_pos hα ht_pos (u - y))]
          have h1 : |-(q : ℝ) / (2 * t) + ‖u - y‖ ^ 2 / (4 * α * t ^ 2)| ≤
              (q : ℝ) / t₀ + R_pos / (α * t₀ ^ 2) := by
            have htri : |-(q : ℝ) / (2 * t) + ‖u - y‖ ^ 2 / (4 * α * t ^ 2)| ≤
                |-(q : ℝ) / (2 * t)| + |‖u - y‖ ^ 2 / (4 * α * t ^ 2)| := abs_add_le _ _
            have ha1 : |-(q : ℝ) / (2 * t)| ≤ (q : ℝ) / t₀ := by
              rw [neg_div, abs_neg, abs_of_nonneg (by positivity)]
              refine div_le_div_of_nonneg_left (Nat.cast_nonneg q) ht₀ (by linarith)
            have ha2 : |‖u - y‖ ^ 2 / (4 * α * t ^ 2)| ≤ R_pos / (α * t₀ ^ 2) := by
              rw [abs_of_nonneg (by positivity)]
              have hu_le : ‖u - y‖ ^ 2 ≤ R_pos := by
                have h0 : ‖distSq u‖ ≤ R := hR u hu
                simp only [distSq] at h0
                rw [Real.norm_of_nonneg (sq_nonneg _)] at h0
                exact h0.trans (le_max_left _ _)
              have ht_sq : t₀ ^ 2 ≤ 4 * t ^ 2 := by
                have hdiff : 0 ≤ (2 * t - t₀) * (2 * t + t₀) :=
                  mul_nonneg (by linarith) (by linarith)
                linarith
              have hden : α * t₀ ^ 2 ≤ 4 * α * t ^ 2 := by
                calc α * t₀ ^ 2 ≤ α * (4 * t ^ 2) := mul_le_mul_of_nonneg_left ht_sq hα.le
                  _ = 4 * α * t ^ 2 := by ring
              calc ‖u - y‖ ^ 2 / (4 * α * t ^ 2)
                  ≤ R_pos / (4 * α * t ^ 2) :=
                    div_le_div_of_nonneg_right hu_le (by positivity)
                _ ≤ R_pos / (α * t₀ ^ 2) :=
                    div_le_div_of_nonneg_left (le_max_right _ _) (by positivity) hden
            linarith
          have h2 : gaussKernel q α t (u - y) ≤
              (4 * Real.pi * α * (t₀ / 2)) ^ (-(q : ℝ) / 2) := by
            unfold gaussKernel
            have hexp_le : Real.exp (- ‖u - y‖ ^ 2 / (4 * α * t)) ≤ 1 := by
              rw [← Real.exp_zero, Real.exp_le_exp, neg_div]
              have hnn : 0 ≤ ‖u - y‖ ^ 2 / (4 * α * t) := by positivity
              linarith
            have hrpow_le : (4 * Real.pi * α * t) ^ (-(q : ℝ) / 2) ≤
                (4 * Real.pi * α * (t₀ / 2)) ^ (-(q : ℝ) / 2) := by
              have hb1 : 0 < 4 * Real.pi * α * (t₀ / 2) := by positivity
              have hb2 : 4 * Real.pi * α * (t₀ / 2) ≤ 4 * Real.pi * α * t := by nlinarith
              rw [show (-(q : ℝ) / 2) = -((q : ℝ) / 2) by ring,
                Real.rpow_neg (by positivity), Real.rpow_neg hb1.le]
              exact inv_anti₀ (Real.rpow_pos_of_pos hb1 _)
                (Real.rpow_le_rpow hb1.le hb2 (by positivity))
            calc (4 * Real.pi * α * t) ^ (-(q : ℝ) / 2) *
                  Real.exp (- ‖u - y‖ ^ 2 / (4 * α * t))
                ≤ (4 * Real.pi * α * (t₀ / 2)) ^ (-(q : ℝ) / 2) * 1 :=
                  mul_le_mul hrpow_le hexp_le (Real.exp_pos _).le (by positivity)
              _ = (4 * Real.pi * α * (t₀ / 2)) ^ (-(q : ℝ) / 2) := mul_one _
          have h3 : |φ u| ≤ M := hM_bd u
          calc |-(q : ℝ) / (2 * t) + ‖u - y‖ ^ 2 / (4 * α * t ^ 2)| *
                gaussKernel q α t (u - y) * |φ u|
              ≤ ((q : ℝ) / t₀ + R_pos / (α * t₀ ^ 2)) *
                  (4 * Real.pi * α * (t₀ / 2)) ^ (-(q : ℝ) / 2) * M :=
                mul_le_mul (mul_le_mul h1 h2 (gaussKernel_nonneg hα ht_pos _) (by positivity))
                  h3 (abs_nonneg _) (by positivity)
            _ = C_dom := rfl
        · have hφ0 : φ u = 0 := image_eq_zero_of_notMem_tsupport hu
          simp [bound_u, indicator_of_notMem hu, Ft', hφ0])
      hbound_u_int
      (ae_of_all _ fun u t ht => by
        have ht_pos : 0 < t := by linarith [ht.1]
        exact (hasDerivAt_gaussKernel_time hα ht_pos y u).mul_const (φ u))).2
    have hg_eq : g =ᶠ[𝓝 t₀] fun t => ∫ u : Euc q, Ft t u := by
      filter_upwards [Ioi_mem_nhds ht₀] with t ht
      rw [mem_Ioi] at ht
      exact hg_pos ht
    have hderiv_val : ∫ u : Euc q, Ft' t₀ u = g' t₀ := by
      have hc_k : ContDiff ℝ (∞ : WithTop ℕ∞) (fun x : Euc q => gaussKernel q α t₀ (x - y)) := by
        unfold gaussKernel
        refine contDiff_const.mul (Real.contDiff_exp.comp ?_)
        exact (((contDiff_id.sub contDiff_const).norm_sq ℝ).neg).div_const _
      have hcongr1 : ∫ u : Euc q, Ft' t₀ u =
          α * ∑ i : Fin q, ∫ u : Euc q,
            pd i (pd i (fun x : Euc q => gaussKernel q α t₀ (x - y))) u * φ u := by
        have hpt : ∀ u : Euc q, Ft' t₀ u =
            α * ∑ i : Fin q,
              pd i (pd i (fun x : Euc q => gaussKernel q α t₀ (x - y))) u * φ u := by
          intro u
          simp only [Ft', ← laplacian_gaussKernel_sub hα ht₀ y u, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
        simp_rw [hpt, integral_const_mul]
        congr 1
        refine integral_finsetSum _ fun i _ => ?_
        have hd1 : ContDiff ℝ (∞ : WithTop ℕ∞)
            (pd i (fun z : Euc q => gaussKernel q α t₀ (z - y))) :=
          (hc_k.fderiv_right (by simp)).clm_apply contDiff_const
        have hc2 : Continuous (pd i (pd i (fun x : Euc q => gaussKernel q α t₀ (x - y)))) :=
          (hd1.continuous_fderiv (by simp)).clm_apply continuous_const
        exact (hc2.mul hφ.1.continuous).integrable_of_hasCompactSupport hφ.2.1.mul_left
      rw [hcongr1]
      simp only [g']
      congr 1
      have hibp_each : ∀ i : Fin q,
          ∫ u : Euc q, pd i (pd i (fun x : Euc q => gaussKernel q α t₀ (x - y))) u * φ u =
            ∫ u : Euc q, gaussKernel q α t₀ (u - y) * pd i (pd i φ) u := by
        intro i
        let K0 : Euc q → ℝ := fun x => gaussKernel q α t₀ (x - y)
        let ei : Euc q := EuclideanSpace.single i (1 : ℝ)
        have hd1 : ContDiff ℝ (∞ : WithTop ℕ∞) (pd i K0) :=
          (hc_k.fderiv_right (by simp)).clm_apply contDiff_const
        have hK1_diff : Differentiable ℝ (pd i K0) := hd1.differentiable (by simp)
        have hK0_diff : Differentiable ℝ K0 := hc_k.differentiable (by simp)
        have hφ_diff : Differentiable ℝ φ := hφ.1.differentiable (by simp)
        have hφ1 : pd i φ ∈ testFunctions B := pd_mem_testFunctions hφ i
        have hφ1_diff : Differentiable ℝ (pd i φ) := hφ1.1.differentiable (by simp)
        have hφ2 : pd i (pd i φ) ∈ testFunctions B := pd_mem_testFunctions hφ1 i
        have hK2_cont : Continuous (fun u => fderiv ℝ (pd i K0) u ei) :=
          (hd1.continuous_fderiv (by simp)).clm_apply continuous_const
        have hK1_cont : Continuous (pd i K0) := hd1.continuous
        have step1 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
          (μ := volume) (f := pd i K0) (g := φ) (v := ei)
          ((hK2_cont.mul hφ.1.continuous).integrable_of_hasCompactSupport hφ.2.1.mul_left)
          ((hK1_cont.mul hφ1.1.continuous).integrable_of_hasCompactSupport hφ1.2.1.mul_left)
          ((hK1_cont.mul hφ.1.continuous).integrable_of_hasCompactSupport hφ.2.1.mul_left)
          (fun x _ => hK1_diff x) (fun x _ => hφ_diff x)
        have step2 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
          (μ := volume) (f := K0) (g := pd i φ) (v := ei)
          ((hK1_cont.mul hφ1.1.continuous).integrable_of_hasCompactSupport hφ1.2.1.mul_left)
          ((hK0_diff.continuous.mul hφ2.1.continuous).integrable_of_hasCompactSupport
            hφ2.2.1.mul_left)
          ((hK0_diff.continuous.mul hφ1.1.continuous).integrable_of_hasCompactSupport
            hφ1.2.1.mul_left)
          (fun x _ => hK0_diff x) (fun x _ => hφ1_diff x)
        change ∫ u : Euc q, fderiv ℝ (pd i K0) u ei * φ u =
          ∫ u : Euc q, K0 u * fderiv ℝ (pd i φ) u ei
        change ∫ u : Euc q, pd i K0 u * pd i φ u =
          - (∫ u : Euc q, fderiv ℝ (pd i K0) u ei * φ u) at step1
        change ∫ u : Euc q, K0 u * fderiv ℝ (pd i φ) u ei =
          - (∫ u : Euc q, pd i K0 u * pd i φ u) at step2
        linarith
      simp_rw [hibp_each]
      rw [← integral_finsetSum]
      · refine integral_congr_ae (ae_of_all _ fun u => ?_)
        dsimp only
        rw [← Finset.mul_sum]
      · intro i _
        have hi2 : pd i (pd i φ) ∈ testFunctions B :=
          pd_mem_testFunctions (pd_mem_testFunctions hφ i) i
        have hc0 : Continuous (fun u : Euc q => gaussKernel q α t₀ (u - y)) := by
          unfold gaussKernel; fun_prop
        exact (hc0.mul hi2.1.continuous).integrable_of_hasCompactSupport hi2.2.1.mul_left
    rw [← hderiv_val]
    exact hparam.congr_of_eventuallyEq hg_eq
  -- 3. Apply FTC on `(0, ∞)` to `E(t) = - exp(-t) * g(t)`
  let E : ℝ → ℝ := fun t => - Real.exp (-t) * g t
  let E' : ℝ → ℝ := fun t => Real.exp (-t) * (g t - g' t)
  have hE_cont0 : ContinuousWithinAt E (Ici (0 : ℝ)) 0 := by
    have h1 : Tendsto (fun t : ℝ => - Real.exp (-t)) (𝓝[>] (0 : ℝ)) (𝓝 (- Real.exp (-0))) :=
      tendsto_nhdsWithin_of_tendsto_nhds
        ((Real.continuous_exp.comp continuous_neg).continuousAt.tendsto.neg)
    have hE_ioi : Tendsto E (𝓝[>] (0 : ℝ)) (𝓝 (E 0)) := by
      have h0 : E 0 = - Real.exp (-0) * φ y := by simp [E, g]
      rw [h0]
      exact h1.mul hg_tendsto_zero
    rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
    rw [Metric.tendsto_nhdsWithin_nhds] at hE_ioi
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := hE_ioi ε hε
    refine ⟨δ, hδ_pos, fun t ht hdist => ?_⟩
    rw [mem_Ici] at ht
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simpa using hε
    · exact hδ ht_pos hdist
  have hE_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt E (E' t) t := by
    intro t ht
    have h1 : HasDerivAt (fun τ : ℝ => - Real.exp (-τ)) (Real.exp (-t)) t := by
      convert ((hasDerivAt_neg t).exp).neg using 1
      ring
    convert h1.mul (hg_deriv t ht) using 1
    simp only [E']
    ring
  have hE_top : Tendsto E atTop (𝓝 0) := by
    have hg_bd : ∀ t : ℝ, 0 < t → |g t| ≤ M := by
      intro t ht
      rw [hg_pos ht, ← Real.norm_eq_abs]
      calc ‖∫ u : Euc q, gaussKernel q α t (u - y) * φ u‖
          ≤ ∫ u : Euc q, ‖gaussKernel q α t (u - y) * φ u‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ u : Euc q, gaussKernel q α t (u - y) * M := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
              (((integrable_gaussKernel hα ht).comp_sub_right y).mul_const M)
              (ae_of_all _ fun u => ?_)
            dsimp only
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussKernel_pos hα ht (u - y))]
            exact mul_le_mul_of_nonneg_left (hM_bd u) (gaussKernel_nonneg hα ht (u - y))
        _ = M := by
            rw [integral_mul_const,
              integral_sub_right_eq_self (fun a => gaussKernel q α t a) y,
              integral_gaussKernel hα ht, one_mul]
    have htop_bound : Tendsto (fun t : ℝ => Real.exp (-t) * M) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.mul_const M)
    refine squeeze_zero_norm' ?_ htop_bound
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    simp only [E, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (hg_bd t ht) (Real.exp_pos _).le
  have hE'_int : IntegrableOn E' (Ioi (0 : ℝ)) := by
    obtain ⟨M_lap, _, hM_lap_nn, _, hM_lap_bd, _⟩ :=
      exists_lipschitz_and_bound_of_testFunctions
        (B := univ) (φ := fun u => ∑ i : Fin q, pd i (pd i φ) u)
        ⟨by
          refine ContDiff.sum fun i _ => ?_
          exact (pd_mem_testFunctions (pd_mem_testFunctions hφ i) i).1,
         hlap_cpt, subset_univ _⟩
    have hexp_int : IntegrableOn (fun t : ℝ => (M + α * M_lap) * Real.exp (-t)) (Ioi 0) := by
      have h0 := integrableOn_rpow_mul_exp_neg_rpow (by norm_num : (-1 : ℝ) < 0) zero_lt_one
      refine IntegrableOn.congr_fun (Integrable.const_mul h0 (M + α * M_lap))
        (fun t _ => by simp) measurableSet_Ioi
    let ΨE : ℝ × Euc q → ℝ := fun tu =>
      Real.exp (-tu.1) * (gaussKernel q α tu.1 (tu.2 - y) *
        (φ tu.2 - α * ∑ i : Fin q, pd i (pd i φ) tu.2))
    have hΨE_cont : ContinuousOn ΨE (Ioi (0 : ℝ) ×ˢ (univ : Set (Euc q))) := by
      intro tu ⟨htu, _⟩
      rw [mem_Ioi] at htu
      unfold ΨE gaussKernel
      refine ContinuousAt.continuousWithinAt ?_
      have hbase_ne : 4 * Real.pi * α * tu.1 ≠ 0 := by positivity
      refine (Real.continuous_exp.continuousAt.comp continuousAt_fst.neg).mul ?_
      refine ((ContinuousAt.rpow_const (continuousAt_const.mul continuousAt_fst)
        (Or.inl hbase_ne)).mul ?_).mul ?_
      · refine Real.continuous_exp.continuousAt.comp ?_
        exact ((continuousAt_snd.sub continuousAt_const).norm.pow 2 |>.neg).div
          (continuousAt_const.mul continuousAt_fst) (by positivity)
      · exact (hφ.1.continuous.sub (continuous_const.mul hlap_cont)).continuousAt.comp
          continuousAt_snd
    have hprod_eq : (volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure (Euc q)) =
        (volume : Measure (ℝ × Euc q)).restrict (Ioi (0 : ℝ) ×ˢ (univ : Set (Euc q))) := by
      rw [Measure.volume_eq_prod, Measure.restrict_prod_eq_prod_univ]
    have hΨE_aesm : AEStronglyMeasurable ΨE
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure (Euc q))) := by
      rw [hprod_eq]
      exact hΨE_cont.aestronglyMeasurable (measurableSet_Ioi.prod MeasurableSet.univ)
    have hE'_eq : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
        ∫ u : Euc q, ΨE (t, u) = E' t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [mem_Ioi] at ht
      simp only [ΨE, E', g', hg_pos ht]
      have hgu : Integrable (fun u : Euc q => gaussKernel q α t (u - y) * φ u) := by
        refine (((integrable_gaussKernel hα ht).comp_sub_right y).mul_const M).mono'
          ((((integrable_gaussKernel hα ht).comp_sub_right y).aestronglyMeasurable).mul
            hφ.1.continuous.aestronglyMeasurable) ?_
        filter_upwards with u
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussKernel_pos hα ht (u - y))]
        exact mul_le_mul_of_nonneg_left (hM_bd u) (gaussKernel_nonneg hα ht (u - y))
      have hgl : Integrable (fun u : Euc q =>
          gaussKernel q α t (u - y) * (∑ i : Fin q, pd i (pd i φ) u)) := by
        refine (((integrable_gaussKernel hα ht).comp_sub_right y).mul_const M_lap).mono'
          ((((integrable_gaussKernel hα ht).comp_sub_right y).aestronglyMeasurable).mul
            hlap_cont.aestronglyMeasurable) ?_
        filter_upwards with u
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussKernel_pos hα ht (u - y))]
        exact mul_le_mul_of_nonneg_left (hM_lap_bd u) (gaussKernel_nonneg hα ht (u - y))
      rw [integral_const_mul]
      congr 1
      have hrew : (fun u : Euc q =>
          gaussKernel q α t (u - y) * (φ u - α * ∑ i : Fin q, pd i (pd i φ) u)) =
          fun u : Euc q => gaussKernel q α t (u - y) * φ u -
            α * (gaussKernel q α t (u - y) * ∑ i : Fin q, pd i (pd i φ) u) := by
        ext u; ring
      rw [hrew, integral_sub hgu (hgl.const_mul α), integral_const_mul]
    have hE'_aesm : AEStronglyMeasurable E' (volume.restrict (Ioi (0 : ℝ))) :=
      hΨE_aesm.integral_prod_right'.congr hE'_eq
    refine hexp_int.mono' hE'_aesm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [mem_Ioi] at ht
    simp only [E', g', hg_pos ht, Real.norm_eq_abs, abs_mul,
      abs_of_pos (Real.exp_pos _)]
    have hb1 : |∫ u : Euc q, gaussKernel q α t (u - y) * φ u| ≤ M := by
      rw [← Real.norm_eq_abs]
      calc ‖∫ u : Euc q, gaussKernel q α t (u - y) * φ u‖
          ≤ ∫ u : Euc q, ‖gaussKernel q α t (u - y) * φ u‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ u : Euc q, gaussKernel q α t (u - y) * M := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
              (((integrable_gaussKernel hα ht).comp_sub_right y).mul_const M)
              (ae_of_all _ fun u => ?_)
            dsimp only
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussKernel_pos hα ht (u - y))]
            exact mul_le_mul_of_nonneg_left (hM_bd u) (gaussKernel_nonneg hα ht (u - y))
        _ = M := by
            rw [integral_mul_const, integral_sub_right_eq_self (fun a => gaussKernel q α t a) y,
              integral_gaussKernel hα ht, one_mul]
    have hb2 : |∫ u : Euc q, gaussKernel q α t (u - y) * ∑ i : Fin q, pd i (pd i φ) u| ≤
        M_lap := by
      rw [← Real.norm_eq_abs]
      calc ‖∫ u : Euc q, gaussKernel q α t (u - y) * ∑ i : Fin q, pd i (pd i φ) u‖
          ≤ ∫ u : Euc q, ‖gaussKernel q α t (u - y) * ∑ i : Fin q, pd i (pd i φ) u‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ u : Euc q, gaussKernel q α t (u - y) * M_lap := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
              (((integrable_gaussKernel hα ht).comp_sub_right y).mul_const M_lap)
              (ae_of_all _ fun u => ?_)
            dsimp only
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussKernel_pos hα ht (u - y))]
            exact mul_le_mul_of_nonneg_left (hM_lap_bd u) (gaussKernel_nonneg hα ht (u - y))
        _ = M_lap := by
            rw [integral_mul_const, integral_sub_right_eq_self (fun a => gaussKernel q α t a) y,
              integral_gaussKernel hα ht, one_mul]
    have htri : |(∫ u : Euc q, gaussKernel q α t (u - y) * φ u) -
        α * ∫ u : Euc q, gaussKernel q α t (u - y) * ∑ i : Fin q, pd i (pd i φ) u| ≤
        M + α * M_lap := by
      calc |(∫ u : Euc q, gaussKernel q α t (u - y) * φ u) -
            α * ∫ u : Euc q, gaussKernel q α t (u - y) * ∑ i : Fin q, pd i (pd i φ) u|
          ≤ |∫ u : Euc q, gaussKernel q α t (u - y) * φ u| +
              |α * ∫ u : Euc q, gaussKernel q α t (u - y) * ∑ i : Fin q, pd i (pd i φ) u| :=
            abs_sub _ _
        _ ≤ M + α * M_lap := by
            rw [abs_mul, abs_of_pos hα]
            linarith [mul_le_mul_of_nonneg_left hb2 hα.le]
    calc Real.exp (-t) *
          |(∫ u : Euc q, gaussKernel q α t (u - y) * φ u) -
            α * ∫ u : Euc q, gaussKernel q α t (u - y) * ∑ i : Fin q, pd i (pd i φ) u|
        ≤ Real.exp (-t) * (M + α * M_lap) :=
          mul_le_mul_of_nonneg_left htri (Real.exp_pos _).le
      _ = (M + α * M_lap) * Real.exp (-t) := by ring
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hE_cont0 hE_deriv hE'_int hE_top
  have hE0 : 0 - E 0 = φ y := by
    simp [E, g]
  rw [hE0] at hftc
  rw [← hftc]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  rw [mem_Ioi] at ht
  simp only [E', g', hg_pos ht]
  congr 1
  have hgu : Integrable (fun u : Euc q => gaussKernel q α t (u - y) * φ u) := by
    refine (((integrable_gaussKernel hα ht).comp_sub_right y).mul_const M).mono'
      ((((integrable_gaussKernel hα ht).comp_sub_right y).aestronglyMeasurable).mul
        hφ.1.continuous.aestronglyMeasurable) ?_
    filter_upwards with u
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussKernel_pos hα ht (u - y))]
    exact mul_le_mul_of_nonneg_left (hM_bd u) (gaussKernel_nonneg hα ht (u - y))
  have hgl : Integrable (fun u : Euc q =>
      gaussKernel q α t (u - y) * (∑ i : Fin q, pd i (pd i φ) u)) :=
    (hlap_int.norm.const_mul ((4 * Real.pi * α * t) ^ (-(q : ℝ) / 2))).mono'
      ((((integrable_gaussKernel hα ht).comp_sub_right y).aestronglyMeasurable).mul
        hlap_cont.aestronglyMeasurable) (ae_of_all _ fun u => by
          unfold gaussKernel
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
          have hexp_le : Real.exp (- ‖u - y‖ ^ 2 / (4 * α * t)) ≤ 1 := by
            rw [← Real.exp_zero, Real.exp_le_exp, neg_div]
            have hnn : 0 ≤ ‖u - y‖ ^ 2 / (4 * α * t) := by positivity
            linarith
          rw [abs_of_pos (by positivity)]
          calc (4 * Real.pi * α * t) ^ (-(q : ℝ) / 2) *
                Real.exp (- ‖u - y‖ ^ 2 / (4 * α * t)) * |∑ i : Fin q, pd i (pd i φ) u|
              ≤ (4 * Real.pi * α * t) ^ (-(q : ℝ) / 2) * 1 * |∑ i : Fin q, pd i (pd i φ) u| := by
                gcongr
            _ = (4 * Real.pi * α * t) ^ (-(q : ℝ) / 2) * |∑ i : Fin q, pd i (pd i φ) u| := by
                ring)
  have hrew : (fun u : Euc q =>
      gaussKernel q α t (u - y) * (φ u - α * ∑ i : Fin q, pd i (pd i φ) u)) =
      fun u : Euc q => gaussKernel q α t (u - y) * φ u -
        α * (gaussKernel q α t (u - y) * ∑ i : Fin q, pd i (pd i φ) u) := by
    ext u; ring
  rw [hrew, integral_sub hgu (hgl.const_mul α), integral_const_mul]

/-- Weak resolvent equation for `w = freeResolvent B s l` tested against any `φ ∈ C_c^∞(B)`:
`∫_B φ (1 - w) = s l² ∫_B ∇φ · ∇w`. -/
theorem freeResolvent_weak_eq {q : ℕ} {B : Set (Euc q)} {s l : ℝ}
    (hs : 0 < s) (hl : 0 < l) (hB_meas : MeasurableSet B) (hB_fin : volume B < ⊤)
    {φ : Euc q → ℝ} (hφ : φ ∈ testFunctions B) :
    IntegrableOn (fun u => φ u * (1 - freeResolvent B s l u)) B ∧
    IntegrableOn (fun u => ∑ i : Fin q, pd i φ u * pd i (freeResolvent B s l) u) B ∧
    ∫ u in B, φ u * (1 - freeResolvent B s l u) =
      s * l ^ 2 * ∫ u in B, ∑ i : Fin q, pd i φ u * pd i (freeResolvent B s l) u := by
  set α : ℝ := s * l ^ 2
  have hα : 0 < α := by positivity
  set w : Euc q → ℝ := freeResolvent B s l
  have hw_diff : Differentiable ℝ w := differentiable_freeResolvent hs hl hB_meas hB_fin
  obtain ⟨Mw, hMw_nn, hMw⟩ := norm_fderiv_freeResolvent_le hs hl hB_meas hB_fin
  have hφ_int : Integrable φ := hφ.1.continuous.integrable_of_hasCompactSupport hφ.2.1
  have hφw_int_all : Integrable (fun u => φ u * w u) := by
    refine hφ_int.norm.mono' (hφ.1.continuous.aestronglyMeasurable.mul
      hw_diff.continuous.aestronglyMeasurable) ?_
    filter_upwards with u
    obtain ⟨hw0, hw1⟩ := freeResolvent_bounds hs hl hB_meas u
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg hw0]
    exact (mul_le_mul_of_nonneg_left hw1 (abs_nonneg _)).trans_eq (mul_one _)
  have hφ1w_int : Integrable (fun u => φ u * (1 - w u)) := by
    have h_eq : (fun u => φ u * (1 - w u)) = fun u => φ u - φ u * w u := by ext u; ring
    rw [h_eq]
    exact hφ_int.sub hφw_int_all
  have hpd_w_bd : ∀ i : Fin q, ∀ u : Euc q, |pd i w u| ≤ Mw := fun i u => by
    unfold pd
    rw [← Real.norm_eq_abs]
    calc ‖fderiv ℝ w u (EuclideanSpace.single i (1 : ℝ))‖
        ≤ ‖fderiv ℝ w u‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ Mw * 1 := by
          have h1 : ‖(EuclideanSpace.single i (1 : ℝ) : Euc q)‖ = 1 := by
            rw [EuclideanSpace.norm_eq]
            simp
          rw [h1]
          exact mul_le_mul_of_nonneg_right (hMw u) zero_le_one
      _ = Mw := mul_one _
  have hgrad_each_int : ∀ i : Fin q, Integrable (fun u => pd i φ u * pd i w u) := fun i => by
    have hi : pd i φ ∈ testFunctions B := pd_mem_testFunctions hφ i
    have hi_int : Integrable (pd i φ) := hi.1.continuous.integrable_of_hasCompactSupport hi.2.1
    refine (hi_int.norm.mul_const Mw).mono'
      (hi.1.continuous.aestronglyMeasurable.mul
        (aestronglyMeasurable_pd_of_differentiable hw_diff i volume)) ?_
    filter_upwards with u
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hpd_w_bd i u) (abs_nonneg _)
  have hgrad_sum_int : Integrable (fun u => ∑ i : Fin q, pd i φ u * pd i w u) :=
    integrable_finsetSum _ fun i _ => hgrad_each_int i
  refine ⟨hφ1w_int.integrableOn, hgrad_sum_int.integrableOn, ?_⟩
  have hlhs_univ : ∫ u in B, φ u * (1 - w u) =
      (∫ y in B, φ y) - ∫ u : Euc q, w u * φ u := by
    have h1 : ∫ u in B, φ u * (1 - w u) = ∫ u : Euc q, φ u * (1 - w u) := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => ?_
      have hnot : u ∉ tsupport φ := fun hm => hu (hφ.2.2 hm)
      rw [image_eq_zero_of_notMem_tsupport hnot, zero_mul]
    have h2 : ∫ y in B, φ y = ∫ u : Euc q, φ u := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => ?_
      exact image_eq_zero_of_notMem_tsupport fun hm => hu (hφ.2.2 hm)
    rw [h1, h2]
    have h_eq : (fun u => φ u * (1 - w u)) = fun u => φ u - w u * φ u := by ext u; ring
    have hwf_int : Integrable (fun u => w u * φ u) :=
      hφw_int_all.congr (ae_of_all _ fun u => mul_comm _ _)
    rw [h_eq, integral_sub hφ_int hwf_int]
  have hrhs_univ : ∫ u in B, (∑ i : Fin q, pd i φ u * pd i w u) =
      - (∫ u : Euc q, w u * (∑ i : Fin q, pd i (pd i φ) u)) := by
    have h1 : ∫ u in B, (∑ i : Fin q, pd i φ u * pd i w u) =
        ∫ u : Euc q, (∑ i : Fin q, pd i φ u * pd i w u) := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => ?_
      refine Finset.sum_eq_zero fun i _ => ?_
      have hi : pd i φ ∈ testFunctions B := pd_mem_testFunctions hφ i
      rw [image_eq_zero_of_notMem_tsupport fun hm => hu (hi.2.2 hm), zero_mul]
    rw [h1, integral_finsetSum _ (fun i _ => hgrad_each_int i)]
    have hibp : ∀ i : Fin q,
        ∫ u : Euc q, pd i φ u * pd i w u = - (∫ u : Euc q, w u * pd i (pd i φ) u) := by
      intro i
      let ei : Euc q := EuclideanSpace.single i (1 : ℝ)
      have hi1 : pd i φ ∈ testFunctions B := pd_mem_testFunctions hφ i
      have hi2 : pd i (pd i φ) ∈ testFunctions B := pd_mem_testFunctions hi1 i
      have hi1_int : Integrable (pd i φ) := hi1.1.continuous.integrable_of_hasCompactSupport hi1.2.1
      have hi2_int : Integrable (pd i (pd i φ)) :=
        hi2.1.continuous.integrable_of_hasCompactSupport hi2.2.1
      have hw_hi2 : Integrable (fun u => fderiv ℝ (pd i φ) u ei * w u) := by
        refine hi2_int.norm.mono' (hi2.1.continuous.aestronglyMeasurable.mul
          hw_diff.continuous.aestronglyMeasurable) ?_
        filter_upwards with u
        obtain ⟨hw0, hw1⟩ := freeResolvent_bounds hs hl hB_meas u
        change ‖pd i (pd i φ) u * w u‖ ≤ ‖pd i (pd i φ) u‖
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg hw0]
        exact (mul_le_mul_of_nonneg_left hw1 (abs_nonneg _)).trans_eq (mul_one _)
      have hw_hi1 : Integrable (fun u => pd i φ u * w u) := by
        refine hi1_int.norm.mono' (hi1.1.continuous.aestronglyMeasurable.mul
          hw_diff.continuous.aestronglyMeasurable) ?_
        filter_upwards with u
        obtain ⟨hw0, hw1⟩ := freeResolvent_bounds hs hl hB_meas u
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg hw0]
        exact (mul_le_mul_of_nonneg_left hw1 (abs_nonneg _)).trans_eq (mul_one _)
      have hstep := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
        (μ := volume) (f := pd i φ) (g := w) (v := ei)
        hw_hi2 (hgrad_each_int i) hw_hi1
        (fun x _ => (hi1.1.differentiable (by simp)) x)
        (fun x _ => hw_diff x)
      change ∫ u : Euc q, pd i φ u * pd i w u = - (∫ u : Euc q, pd i (pd i φ) u * w u) at hstep
      rw [hstep]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun u => mul_comm _ _)
    simp_rw [hibp, Finset.sum_neg_distrib, neg_inj, Finset.mul_sum]
    rw [integral_finsetSum]
    intro i _
    have hi2 : pd i (pd i φ) ∈ testFunctions B :=
      pd_mem_testFunctions (pd_mem_testFunctions hφ i) i
    have hi2_int : Integrable (pd i (pd i φ)) :=
      hi2.1.continuous.integrable_of_hasCompactSupport hi2.2.1
    refine hi2_int.norm.mono' (hw_diff.continuous.aestronglyMeasurable.mul
      hi2.1.continuous.aestronglyMeasurable) ?_
    filter_upwards with u
    obtain ⟨hw0, hw1⟩ := freeResolvent_bounds hs hl hB_meas u
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg hw0]
    calc w u * |pd i (pd i φ) u| ≤ 1 * |pd i (pd i φ) u| :=
          mul_le_mul_of_nonneg_right hw1 (abs_nonneg _)
      _ = |pd i (pd i φ) u| := one_mul _
  rw [hlhs_univ, hrhs_univ]
  suffices hmain :
      ∫ u : Euc q, w u * (φ u - α * ∑ i : Fin q, pd i (pd i φ) u) = ∫ y in B, φ y by
    have hwf : Integrable (fun u => w u * φ u) :=
      hφw_int_all.congr (ae_of_all _ fun u => mul_comm _ _)
    have hwlap : Integrable (fun u => w u * ∑ i : Fin q, pd i (pd i φ) u) := by
      rw [show (fun u => w u * ∑ i : Fin q, pd i (pd i φ) u) =
          fun u => ∑ i : Fin q, w u * pd i (pd i φ) u by ext u; rw [Finset.mul_sum]]
      refine integrable_finsetSum _ fun i _ => ?_
      have hi2 : pd i (pd i φ) ∈ testFunctions B :=
        pd_mem_testFunctions (pd_mem_testFunctions hφ i) i
      have hi2_int : Integrable (pd i (pd i φ)) :=
        hi2.1.continuous.integrable_of_hasCompactSupport hi2.2.1
      refine hi2_int.norm.mono' (hw_diff.continuous.aestronglyMeasurable.mul
        hi2.1.continuous.aestronglyMeasurable) ?_
      filter_upwards with u
      obtain ⟨hw0, hw1⟩ := freeResolvent_bounds hs hl hB_meas u
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg hw0]
      calc w u * |pd i (pd i φ) u| ≤ 1 * |pd i (pd i φ) u| :=
            mul_le_mul_of_nonneg_right hw1 (abs_nonneg _)
        _ = |pd i (pd i φ) u| := one_mul _
    have hsplit : ∫ u : Euc q, w u * (φ u - α * ∑ i : Fin q, pd i (pd i φ) u) =
        (∫ u : Euc q, w u * φ u) - α * ∫ u : Euc q, w u * ∑ i : Fin q, pd i (pd i φ) u := by
      have h_eq : (fun u => w u * (φ u - α * ∑ i : Fin q, pd i (pd i φ) u)) =
          fun u => w u * φ u - α * (w u * ∑ i : Fin q, pd i (pd i φ) u) := by ext u; ring
      rw [h_eq, integral_sub hwf (hwlap.const_mul α), integral_const_mul]
    rw [hsplit] at hmain
    simp only [α] at hmain
    linarith
  let ψ : Euc q → ℝ := fun u => φ u - α * ∑ i : Fin q, pd i (pd i φ) u
  have hψ_cont : Continuous ψ :=
    hφ.1.continuous.sub (continuous_const.mul
      (continuous_finsetSum _ fun i _ =>
        continuous_pd_of_testFunctions (pd_mem_testFunctions hφ i) i))
  have hψ_cpt : HasCompactSupport ψ := by
    refine hφ.2.1.sub ?_
    refine HasCompactSupport.mul_left ?_
    exact hasCompactSupport_finsetSum Finset.univ (fun i u => pd i (pd i φ) u) fun i _ =>
      (pd_mem_testFunctions (pd_mem_testFunctions hφ i) i).2.1
  obtain ⟨Mψ0, hMψ0⟩ := hψ_cpt.exists_bound_of_continuousOn hψ_cont.continuousOn
  set Mψ : ℝ := max Mψ0 0
  have hMψ_bd : ∀ u : Euc q, |ψ u| ≤ Mψ := fun u => by
    by_cases hu : u ∈ tsupport ψ
    · have h0 : ‖ψ u‖ ≤ Mψ0 := hMψ0 u hu
      rw [Real.norm_eq_abs] at h0
      exact h0.trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hu, abs_zero]
      exact le_max_right _ _
  let μt : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let μB : Measure (Euc q) := volume.restrict B
  let G3 : (ℝ × Euc q) × Euc q → ℝ := fun tyu =>
    Real.exp (-tyu.1.1) * gaussKernel q α tyu.1.1 (tyu.2 - tyu.1.2) * ψ tyu.2
  have hG3_cont : ContinuousOn G3
      ((Ioi (0 : ℝ) ×ˢ B) ×ˢ (univ : Set (Euc q))) := by
    intro tyu ⟨⟨ht, _⟩, _⟩
    rw [mem_Ioi] at ht
    unfold G3 gaussKernel
    refine ContinuousAt.continuousWithinAt ?_
    have hbase_ne : 4 * Real.pi * α * tyu.1.1 ≠ 0 := by positivity
    refine ((Real.continuous_exp.continuousAt.comp
      (continuousAt_fst.comp continuousAt_fst).neg).mul ?_).mul
      (hψ_cont.continuousAt.comp continuousAt_snd)
    refine (ContinuousAt.rpow_const
      (continuousAt_const.mul (continuousAt_fst.comp continuousAt_fst))
      (Or.inl hbase_ne)).mul ?_
    refine Real.continuous_exp.continuousAt.comp ?_
    exact ((continuousAt_snd.sub (continuousAt_snd.comp continuousAt_fst)).norm.pow 2 |>.neg).div
      (continuousAt_const.mul (continuousAt_fst.comp continuousAt_fst)) (by positivity)
  have hG3_meas_eq : (μt.prod μB).prod (volume : Measure (Euc q)) =
      (volume : Measure ((ℝ × Euc q) × Euc q)).restrict
        ((Ioi (0 : ℝ) ×ˢ B) ×ˢ (univ : Set (Euc q))) := by
    simp only [μt, μB]
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod,
      Measure.volume_eq_prod (ℝ × Euc q) (Euc q), Measure.restrict_prod_eq_prod_univ]
  have hG3_aesm : AEStronglyMeasurable G3 ((μt.prod μB).prod (volume : Measure (Euc q))) := by
    rw [hG3_meas_eq]
    exact hG3_cont.aestronglyMeasurable
      ((measurableSet_Ioi.prod hB_meas).prod MeasurableSet.univ)
  have hG3_int : Integrable G3 ((μt.prod μB).prod (volume : Measure (Euc q))) := by
    refine ⟨hG3_aesm, ?_⟩
    have hmeas_norm : AEMeasurable (fun tyu => ENNReal.ofReal ‖G3 tyu‖)
        ((μt.prod μB).prod (volume : Measure (Euc q))) :=
      ENNReal.measurable_ofReal.comp_aemeasurable hG3_aesm.norm.aemeasurable
    rw [hasFiniteIntegral_iff_norm, lintegral_prod _ hmeas_norm]
    have h_inner_u : ∀ᵐ ty ∂(μt.prod μB),
        ∫⁻ u : Euc q, ENNReal.ofReal ‖G3 (ty, u)‖ ≤
          ENNReal.ofReal (Mψ * Real.exp (-ty.1)) := by
      have hmem : ∀ᵐ ty ∂(μt.prod μB), ty ∈ Ioi (0 : ℝ) ×ˢ B := by
        simp only [μt, μB]
        rw [Measure.prod_restrict]
        exact ae_restrict_mem (measurableSet_Ioi.prod hB_meas)
      filter_upwards [hmem] with ty ⟨ht, _⟩
      rw [mem_Ioi] at ht
      have hdom_u : Integrable (fun u : Euc q =>
          Mψ * Real.exp (-ty.1) * gaussKernel q α ty.1 (u - ty.2)) :=
        ((integrable_gaussKernel hα ht).comp_sub_right ty.2).const_mul (Mψ * Real.exp (-ty.1))
      calc ∫⁻ u : Euc q, ENNReal.ofReal ‖G3 (ty, u)‖
          ≤ ∫⁻ u : Euc q, ENNReal.ofReal
              (Mψ * Real.exp (-ty.1) * gaussKernel q α ty.1 (u - ty.2)) := by
            refine lintegral_mono fun u => ENNReal.ofReal_le_ofReal ?_
            unfold G3
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
              abs_of_pos (gaussKernel_pos hα ht (u - ty.2))]
            calc Real.exp (-ty.1) * gaussKernel q α ty.1 (u - ty.2) * |ψ u|
                ≤ Real.exp (-ty.1) * gaussKernel q α ty.1 (u - ty.2) * Mψ :=
                  mul_le_mul_of_nonneg_left (hMψ_bd u)
                    (mul_nonneg (Real.exp_pos _).le (gaussKernel_nonneg hα ht _))
              _ = Mψ * Real.exp (-ty.1) * gaussKernel q α ty.1 (u - ty.2) := by ring
        _ = ENNReal.ofReal
              (∫ u : Euc q, Mψ * Real.exp (-ty.1) * gaussKernel q α ty.1 (u - ty.2)) := by
            rw [← ofReal_integral_eq_lintegral_ofReal hdom_u
              (ae_of_all _ fun u => mul_nonneg (by positivity) (gaussKernel_nonneg hα ht _))]
        _ = ENNReal.ofReal (Mψ * Real.exp (-ty.1)) := by
            rw [integral_const_mul, integral_sub_right_eq_self (fun a => gaussKernel q α ty.1 a) ty.2,
              integral_gaussKernel hα ht, mul_one]
    refine (lintegral_mono_ae h_inner_u).trans_lt ?_
    have hty_int : Integrable (fun ty : ℝ × Euc q => Mψ * Real.exp (-ty.1)) (μt.prod μB) := by
      have hexp_t : Integrable (fun t : ℝ => Mψ * Real.exp (-t)) μt := by
        have h0 := integrableOn_rpow_mul_exp_neg_rpow (by norm_num : (-1 : ℝ) < 0) zero_lt_one
        exact IntegrableOn.congr_fun (Integrable.const_mul h0 Mψ) (fun t _ => by simp)
          measurableSet_Ioi
      have hconst_B : Integrable (fun _ : Euc q => (1 : ℝ)) μB := by
        change IntegrableOn (fun _ : Euc q => (1 : ℝ)) B
        simp [hB_fin]
      simpa using hexp_t.mul_prod hconst_B
    rw [← ofReal_integral_eq_lintegral_ofReal hty_int
      (ae_of_all _ fun ty => mul_nonneg (le_max_right _ _) (Real.exp_pos _).le)]
    exact ENNReal.ofReal_lt_top
  have hwψ_eq : ∫ u : Euc q, w u * ψ u =
      ∫ u : Euc q, (∫ ty, G3 (ty, u) ∂(μt.prod μB)) := by
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    have hty_u_int : Integrable (fun ty : ℝ × Euc q =>
        Real.exp (-ty.1) * gaussKernel q α ty.1 (u - ty.2)) (μt.prod μB) := by
      have hcont_ty : ContinuousOn
          (fun ty : ℝ × Euc q => Real.exp (-ty.1) * gaussKernel q α ty.1 (u - ty.2))
          (Ioi (0 : ℝ) ×ˢ B) := by
        intro ty ⟨ht, _⟩
        rw [mem_Ioi] at ht
        unfold gaussKernel
        refine ContinuousAt.continuousWithinAt ?_
        have hbase_ne : 4 * Real.pi * α * ty.1 ≠ 0 := by positivity
        refine (Real.continuous_exp.continuousAt.comp continuousAt_fst.neg).mul ?_
        refine (ContinuousAt.rpow_const (continuousAt_const.mul continuousAt_fst)
          (Or.inl hbase_ne)).mul ?_
        refine Real.continuous_exp.continuousAt.comp ?_
        exact ((continuousAt_const.sub continuousAt_snd).norm.pow 2 |>.neg).div
          (continuousAt_const.mul continuousAt_fst) (by positivity)
      have haesm_ty : AEStronglyMeasurable
          (fun ty : ℝ × Euc q => Real.exp (-ty.1) * gaussKernel q α ty.1 (u - ty.2))
          (μt.prod μB) := by
        simp only [μt, μB]
        rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
        exact hcont_ty.aestronglyMeasurable (measurableSet_Ioi.prod hB_meas)
      refine ⟨haesm_ty, ?_⟩
      have hm_ty : AEMeasurable
          (fun ty : ℝ × Euc q =>
            ENNReal.ofReal ‖Real.exp (-ty.1) * gaussKernel q α ty.1 (u - ty.2)‖)
          (μt.prod μB) :=
        ENNReal.measurable_ofReal.comp_aemeasurable haesm_ty.norm.aemeasurable
      rw [hasFiniteIntegral_iff_norm, lintegral_prod _ hm_ty]
      have h_in : ∀ᵐ t ∂μt,
          ∫⁻ y, ENNReal.ofReal ‖Real.exp (-t) * gaussKernel q α t (u - y)‖ ∂μB ≤
            ENNReal.ofReal (Real.exp (-t)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        rw [mem_Ioi] at ht
        have hint_y : Integrable (fun y : Euc q => Real.exp (-t) * gaussKernel q α t (u - y)) μB :=
          (integrableOn_gaussKernel_sub hα ht u).const_mul (Real.exp (-t))
        have h_eq_y : (fun y : Euc q =>
            ENNReal.ofReal ‖Real.exp (-t) * gaussKernel q α t (u - y)‖) =
            fun y : Euc q => ENNReal.ofReal (Real.exp (-t) * gaussKernel q α t (u - y)) := by
          ext y
          rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (gaussKernel_nonneg hα ht _))]
        rw [h_eq_y, ← ofReal_integral_eq_lintegral_ofReal hint_y
          (ae_of_all _ fun y => mul_nonneg (Real.exp_pos _).le (gaussKernel_nonneg hα ht _)),
          integral_const_mul]
        refine ENNReal.ofReal_le_ofReal ?_
        calc Real.exp (-t) * (∫ y in B, gaussKernel q α t (u - y))
            = Real.exp (-t) * heatIndicator B α t u := rfl
          _ ≤ Real.exp (-t) * 1 :=
              mul_le_mul_of_nonneg_left (heatIndicator_bounds hα ht hB_meas u).2 (Real.exp_pos _).le
          _ = Real.exp (-t) := mul_one _
      refine (lintegral_mono_ae h_in).trans_lt ?_
      have hexp_t : Integrable (fun t : ℝ => Real.exp (-t)) μt := by
        have h0 := integrableOn_rpow_mul_exp_neg_rpow (by norm_num : (-1 : ℝ) < 0) zero_lt_one
        exact IntegrableOn.congr_fun h0 (fun t _ => by simp) measurableSet_Ioi
      rw [← ofReal_integral_eq_lintegral_ofReal hexp_t
        (ae_of_all _ fun _ => (Real.exp_pos _).le)]
      exact ENNReal.ofReal_lt_top
    dsimp only [G3, w]
    rw [integral_mul_const, integral_prod _ hty_u_int]
    congr 1
    rw [freeResolvent_eq_integral_heatIndicator hs hl hB_meas u]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    dsimp only
    simp only [heatIndicator, integral_const_mul, μB, α]
  change ∫ u : Euc q, w u * ψ u = ∫ y in B, φ y
  rw [hwψ_eq, ← integral_prod_symm G3 hG3_int, integral_prod G3 hG3_int]
  have hty_int_outer : Integrable (fun ty : ℝ × Euc q => ∫ u : Euc q, G3 (ty, u)) (μt.prod μB) :=
    hG3_int.integral_prod_left
  rw [integral_prod_symm _ hty_int_outer]
  refine setIntegral_congr_fun hB_meas fun y _ => ?_
  calc ∫ t, (∫ u : Euc q, G3 ((t, y), u)) ∂μt
      = ∫ t in Ioi (0 : ℝ), Real.exp (-t) *
          (∫ u : Euc q, gaussKernel q α t (u - y) * ψ u) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
        unfold G3
        dsimp only
        have hpull : (fun u : Euc q =>
            Real.exp (-t) * gaussKernel q α t (u - y) * ψ u) =
            fun u : Euc q => Real.exp (-t) * (gaussKernel q α t (u - y) * ψ u) := by
          ext u; ring
        rw [hpull, integral_const_mul]
    _ = φ y := integral_heat_resolvent_pointwise hα hφ y

end Stacks.Joint
end