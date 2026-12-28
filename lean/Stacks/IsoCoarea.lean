-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.Thin
public import Stacks.IsoCutoff
public import Stacks.IsoDivergence

@[expose] public section

noncomputable section

open Drum MeasureTheory Set Real Filter Topology
open scoped ENNReal ContDiff

namespace Stacks.Iso

variable {d : ℕ} {f : Euc d → ℝ} {t : ℝ}

/-- Approximate the integral of an integrable function on a strict
superlevel set. The cutoffs vanish also at the threshold, even if the
level set has positive measure. -/
theorem cutoff_tendsto (hf : Continuous f) (ht : 0 ≤ t)
    {a : Euc d → ℝ} (ha : Integrable a) :
    Tendsto (fun n => ∫ x, cutoff n t (f x) * a x) atTop
      (𝓝 (∫ x in {x | t < |f x|}, a x)) := by
  rw [← integral_indicator (measurableSet_lt measurable_const hf.abs.measurable)]
  refine tendsto_integral_of_dominated_convergence (fun x => |a x|)
    (fun n => (((cutoff_smooth n t).continuous.comp hf).aestronglyMeasurable.mul
      ha.aestronglyMeasurable)) ha.abs ?_ ?_
  · intro n
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_eq_abs, abs_mul, cutoff_eq n ht, step, abs_of_nonneg (smoothTransition.nonneg _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (smoothTransition.le_one _)
  · refine ae_of_all _ fun x => tendsto_const_nhds.congr' ?_
    by_cases h : t < |f x|
    · filter_upwards [step_eventually_one (sub_pos.mpr h)] with n hn
      rw [indicator_of_mem (show x ∈ {x | t < |f x|} from h), cutoff_eq n ht, hn, one_mul]
    · exact Eventually.of_forall fun n => by
        dsimp only
        rw [indicator_of_notMem (show x ∉ {x | t < |f x|} from h), cutoff_eq n ht,
          step_zero n (sub_nonpos.mpr (not_lt.mp h)), zero_mul]

/-- At nonnegative levels this density is exactly the magnitude of the
gradient of the smooth cutoff. It extends to all levels by translation. -/
def density (f : Euc d → ℝ) (n : ℕ) (t : ℝ) (x : Euc d) : ℝ≥0∞ :=
  ENNReal.ofReal (deriv (step n) (|f x| - t)) * ENNReal.ofReal (√(gradSq f x))

theorem density_measurable (hf : ContDiff ℝ 1 f) (n : ℕ) :
    Measurable (Function.uncurry (density f n)) := by
  have hg := gradSq_continuous hf
  have hs := (step_smooth n).continuous_deriv le_rfl
  have h := hs.comp ((hf.continuous.abs.comp (continuous_snd (X := ℝ))).sub continuous_fst)
  exact h.measurable.ennreal_ofReal.mul (hg.sqrt.comp continuous_snd).measurable.ennreal_ofReal

theorem density_eq (hf : ContDiff ℝ 1 f) (ht : 0 ≤ t) (n : ℕ) (x : Euc d) :
    ENNReal.ofReal (√(gradSq (cutoff n t ∘ f) x)) = density f n t x := by
  rw [grad_comp (hf.differentiable one_ne_zero) ((cutoff_smooth n t).differentiable one_ne_zero),
    cutoff_deriv n ht, ENNReal.ofReal_mul (step_deriv_nonneg _ _)]
  rfl

/-- Each vector field gives a lower bound on the same liminf. The
supremum over fields can therefore be taken before integrating in t. -/
theorem perimeter_le_liminf (hf : ContDiff ℝ 1 f) (ht : 0 ≤ t) :
    Domain.perimeter {x | t < |f x|} ≤
      liminf (fun n => ∫⁻ x, density f n t x) atTop := by
  unfold Domain.perimeter
  refine iSup_le fun g => iSup_le fun hg => iSup_le fun hc => iSup_le fun h₁ => ?_
  have h := ENNReal.tendsto_ofReal
    (cutoff_tendsto hf.continuous ht (divergence_integrable hg hc))
  refine h.liminf_eq.ge.trans (liminf_le_liminf (Eventually.of_forall fun n => ?_))
  refine (divergence_bound ((cutoff_smooth n t).comp hf) hg hc h₁).trans ?_
  exact (lintegral_congr (density_eq hf ht n)).le

/-- Integration first in the level variable gives back the full gradient
mass. Restriction to positive levels can only reduce this integral. -/
theorem density_mass (hf : ContDiff ℝ 1 f) (n : ℕ) :
    (∫⁻ t in Ioi (0 : ℝ), ∫⁻ x, density f n t x) ≤ ∫⁻ x, ENNReal.ofReal (√(gradSq f x)) := by
  rw [lintegral_lintegral_swap (density_measurable hf n).aemeasurable]
  refine lintegral_mono fun x => (setLIntegral_le_lintegral _ _).trans ?_
  unfold density
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
    lintegral_sub_left_eq_self (fun s => ENNReal.ofReal (deriv (step n) s)) |f x|,
    step_deriv_integral, one_mul]

/-- The direction of coarea needed for Section B8. Fatou applies to the
measurable approximating integrals, so this proof does not need a
measurable choice of perimeter test fields. -/
theorem coarea_bound (hf : ContDiff ℝ 1 f) :
    (∫⁻ t in Ioi (0 : ℝ), Domain.perimeter {x | t < |f x|}) ≤
      ∫⁻ x, ENNReal.ofReal (√(gradSq f x)) := by
  let F (n : ℕ) (t : ℝ) := ∫⁻ x, density f n t x
  have hm (n : ℕ) : Measurable (F n) := (density_measurable hf n).lintegral_prod_right
  have hfatou := lintegral_liminf_le (μ := volume.restrict (Ioi (0 : ℝ))) (u := atTop) hm
  refine le_trans ?_ (hfatou.trans ?_)
  · refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact perimeter_le_liminf hf (le_of_lt ht)
  · exact liminf_le_of_frequently_le (Eventually.of_forall (density_mass hf)).frequently

end Stacks.Iso
