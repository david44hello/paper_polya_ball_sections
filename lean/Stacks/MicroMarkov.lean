-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.MicroExclude

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Packets Metric
open scoped ContDiff RealInnerProductSpace FourierTransform
namespace Stacks.Micro
variable {d : ℕ} {K : Set (Euc d)} {w : Euc d} {a b : ℝ} {R : ℕ → ℝ}
    {g : ℕ → ℝ → Euc d → ℂ} {v : Euc d → ℝ}
variable {μ : Measure (Point d)}

theorem times_compact (a b : ℝ) : IsCompact (timesAway a b) := by
  have ho : IsClosed (timesAway a b) := isClosed_Icc.preimage continuous_abs
  exact isCompact_Icc.of_isClosed_subset ho (show timesAway a b ⊆ Icc (-b) b from
    fun x hx => abs_le.mp hx.2)

theorem dominated_measure {f h : ℕ → ℝ → ℝ}
    (hi : ∀ᶠ j in atTop, Integrable (h j))
    (ht : Tendsto (fun j => ∫ t, h j t) atTop (𝓝 0))
    (hn : ∀ j t, 0 ≤ h j t)
    (hf : ∀ᶠ j in atTop, ∀ t ∈ timesAway a b, |f j t| ≤ h j t) :
    TendstoInMeasure (volume.restrict (timesAway a b)) f atTop (fun _ => 0) := by
  let ν := volume.restrict (timesAway a b)
  haveI : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (times_compact a b).measure_lt_top.ne
  apply (tendstoInMeasure_iff_measureReal_dist (μ := ν)).mpr
  intro ε hε
  have hu := ht.div_const ε
  rw [zero_div] at hu
  apply squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) _ hu
  filter_upwards [hi,hf] with j hj hk
  rw [le_div_iff₀' hε]
  refine le_trans ?_ ((mul_meas_ge_le_integral_of_nonneg
    (μ := ν) (.of_forall (hn j)) hj.integrableOn ε).trans
    (setIntegral_le_integral hj (.of_forall (hn j))))
  refine mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)) hε.le
  filter_upwards [ae_restrict_mem (timesAway_measurable a b)] with t ht
  intro he
  exact le_trans (show ε ≤ |f j t| by simpa only [dist_zero_right,Real.norm_eq_abs] using he) (hk _ ht)

theorem scan_le {β : Euc d → ℝ} (hβ : Weight β) {δ l : ℝ} (hl : 0 < l)
    (he : ∀ x ∈ closedBall w δ, β x = 1) {u : Euc d → ℂ}
    (hi : Integrable (fun ξ => β (l⁻¹ • ξ) * ‖probe v u ξ‖^2)) :
    |scan l w δ v u| ≤ readBand (fun x => (v x : ℂ)*u x) l β := by
  have hp : 0 ≤ scan l w δ v u := integral_nonneg fun _ => sq_nonneg _
  rw [abs_of_nonneg hp,scan,← integral_indicator measurableSet_ball]
  refine integral_mono_of_nonneg (.of_forall fun ξ =>
    indicator_nonneg (fun _ _ => sq_nonneg _) _) hi (.of_forall fun ξ => ?_)
  by_cases hx : ξ ∈ ball (l • w) (l*δ)
  · rw [indicator_of_mem hx]
    exact le_of_eq (by simp only [he _ (ball_subset_closedBall ((packet_ball hl w ξ).mpr hx)),one_mul,probe])
  rw [indicator_of_notMem hx]
  exact mul_nonneg (hβ.2.2 _).1 (sq_nonneg _)

end Stacks.Micro
