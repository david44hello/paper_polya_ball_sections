-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Stacks.ProfileCore
public import Stacks.PaleyLaplace

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal ComplexConjugate FourierTransform
namespace Stacks.Radial
open Stationary
variable {R : ℝ} {s m : ℕ} {F G : ℂ → ℂ}


variable {η : ℝ → ℝ}

theorem squareLift {A : ℂ → ℂ} (hc : Continuous (fun w : ℂ => A (1-w^2)))
    (hd : ∀ w : ℂ, w ≠ 0 → DifferentiableAt ℂ (fun z : ℂ => A (1-z^2)) w) :
    Differentiable ℂ A := by
  let root := fun z : ℂ => (1-z)^((2:ℕ)⁻¹:ℂ)
  have hs (z : ℂ) : root z ^ 2 = 1-z := Complex.cpow_nat_inv_pow _ two_ne_zero
  have hder (z : ℂ) (hz : z ≠ 1) : DifferentiableAt ℂ A z := by
    let w := fun t : ℂ => root z * ((1-t)/(1-z))^((2:ℕ)⁻¹:ℂ)
    have hb : (1:ℂ)-z ≠ 0 := sub_ne_zero.mpr hz.symm
    have hw : DifferentiableAt ℂ w z := by
      have hdiv : DifferentiableAt ℂ (fun t => (1-t)/(1-z)) z := by fun_prop
      exact (hdiv.cpow_const (by rw [div_self hb]; exact Complex.one_mem_slitPlane)).const_mul _
    have he (t) : w t ^ 2 = 1-t := by
      unfold w
      rw [mul_pow,hs,Complex.cpow_nat_inv_pow _ two_ne_zero,mul_div_cancel₀ _ hb]
    have hp : w z ≠ 0 := fun h => hb (by rw [← he z,h]; simp)
    have H := (hd (w z) hp).comp z hw
    simpa only [Function.comp_def,he,sub_sub_cancel] using H
  intro z
  by_cases hz : z = 1
  · subst z
    have ht : Tendsto root (𝓝 1) (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      have h : Tendsto (fun z => ‖root z‖^2) (𝓝 1) (𝓝 0) := by
        simp_rw [← norm_pow,hs]
        simpa using (show Continuous (fun z : ℂ => ‖1-z‖) by fun_prop).tendsto 1
      simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using h.sqrt
    refine (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
      (Eventually.mono self_mem_nhdsWithin hder) ?_).differentiableAt
    have h := (hc.tendsto 0).comp ht
    simpa [ContinuousAt,Function.comp_def,hs] using h
  exact hder z hz

theorem continuous_average (h : Even.Test R η) (K : ℂ → ℝ → ℂ)
    (hc : Continuous (Function.uncurry K)) :
    Continuous (fun w => ∫ x : ℝ, K w x * (η x : ℂ)) := by
  rw [continuous_iff_continuousAt]
  intro w
  obtain ⟨C,hC⟩ := ((isCompact_closedBall w 1).prod
    (show IsCompact (tsupport η) from h.compact)).exists_bound_of_continuousOn hc.continuousOn
  have hi : Integrable η := h.1.continuous.integrable_of_hasCompactSupport h.compact
  apply continuousAt_of_dominated (bound := fun x => C * ‖η x‖)
  · refine Eventually.of_forall fun z => ?_
    exact (hc.comp (continuous_const.prodMk continuous_id')).aestronglyMeasurable.mul
      hi.ofReal.aestronglyMeasurable
  · filter_upwards [Metric.closedBall_mem_nhds w one_pos] with z hz
    refine ae_of_all _ fun x => ?_
    by_cases hx : η x = 0
    · simp [hx]
    rw [norm_mul,Complex.norm_real]
    exact mul_le_mul_of_nonneg_right (hC (z,x) ⟨hz,subset_tsupport η hx⟩) (norm_nonneg _)
  · exact hi.norm.const_mul _
  · refine ae_of_all _ fun x => ?_
    exact (hc.comp (continuous_id'.prodMk continuous_const)).continuousAt.mul continuousAt_const

theorem analytic_variations (h : Even.Test R η) :
    Differentiable ℂ (variationF η) ∧ Differentiable ℂ (variationG η) := by
  have hi : Integrable η := h.1.continuous.integrable_of_hasCompactSupport h.compact
  have he := Paley.entire h.compact hi
  have hneg : Differentiable ℂ (fun w => laplaceProfile η (-w)) := he.comp differentiable_neg
  have h1 := combinedProfile_variation h.compact hi
  have hc : Continuous (Function.uncurry (fun (w : ℂ) (r : ℝ) =>
      Complex.cosh (w * (r : ℂ)))) := by unfold Function.uncurry; fun_prop
  constructor
  · apply squareLift
    · have ht := intervalIntegral.continuous_parametric_primitive_of_continuous
        (a₀ := 0) (μ := volume) hc
      have hk (z : ℂ) (r : ℝ) : evenSinhDivKernel (1-z^2) r =
          ∫ t in (0:ℝ)..r, Complex.cosh (z*t) := evenSinhDivKernel_of_sq_eq (by ring) _
      unfold variationF
      simp_rw [hk]
      exact continuous_average h (fun w r => ∫ t in (0:ℝ)..r, Complex.cosh (w * t)) ht
    · intro w hw
      have hd := (he.sub hneg).differentiableAt.div
        (show DifferentiableAt ℂ (fun z => 2*z) w by fun_prop) (mul_ne_zero two_ne_zero hw)
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [eventually_ne_nhds hw] with z hz
      change variationF η (1-z^2) = (laplaceProfile η z - laplaceProfile η (-z)) / (2*z)
      rw [← h1,← h1,combinedProfile_odd_part,mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero hz)]
  · apply squareLift
    · unfold variationG
      have hk (z : ℂ) (r : ℝ) : evenCoshKernel (1-z^2) r = Complex.cosh (z*r) :=
        evenCoshKernel_of_sq_eq (by ring) _
      simp_rw [hk]
      exact continuous_average h _ hc
    · intro w _
      have hd : Differentiable ℂ (fun z => (laplaceProfile η z + laplaceProfile η (-z))/2) :=
        (he.add hneg).div_const _
      refine (hd w).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
      dsimp only
      rw [← h1,← h1,combinedProfile_even_part,mul_div_cancel_left₀ _ two_ne_zero]

end Stacks.Radial
