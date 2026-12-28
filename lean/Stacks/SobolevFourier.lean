-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.Regular

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped FourierTransform
namespace Stacks.Sobolev

open scoped SchwartzMap ContDiff Real InnerProductSpace

abbrev LineL2 := Lp ℂ 2 (volume : Measure ℝ)

theorem continuous_transform {g : ℝ → ℂ} (hg : Integrable g) : Continuous (𝓕 g) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ hg

theorem fourier_swap {g h : ℝ → ℂ} (hg : Integrable g) (hh : Integrable h) :
    (∫ x, 𝓕 g x * h x) = ∫ x, g x * 𝓕 h x := by
  simpa using! VectorFourier.integral_bilin_fourierIntegral_eq_flip
    (ContinuousLinearMap.mul ℂ ℂ) (L := innerₗ ℝ)
    Real.continuous_fourierChar continuous_inner hg hh

def test {φ : ℝ → ℝ} (hc : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) : 𝓢(ℝ, ℂ) :=
  (hs.comp_left (g := Complex.ofReal) (by simp)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hc)

theorem fourier_coe {g : ℝ → ℂ} (hg : Integrable g) {u : LineL2}
    (hu : ⇑u =ᵐ[volume] g) : ⇑(𝓕 u : LineL2) =ᵐ[volume] 𝓕 g := by
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp _).locallyIntegrable (by norm_num)) (continuous_transform hg).locallyIntegrable
  intro φ hc hs
  let ψ := test hc hs
  simp only [Complex.real_smul]
  change (∫ x, ψ x * (𝓕 u : LineL2) x) = ∫ x, ψ x * 𝓕 g x
  rw [← fourier_swap ψ.integrable hg]
  have e := congrArg (fun T => T ψ) (Lp.fourier_toTemperedDistribution_eq u)
  simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply,
    smul_eq_mul, SchwartzMap.fourier_coe] at e
  refine e.symm.trans (integral_congr_ae ?_)
  filter_upwards [hu] with x hx
  rw [hx]

theorem inverse_pair (u : LineL2) (ψ : 𝓢(ℝ, ℂ)) :
    (∫ x, ψ x * (𝓕⁻ u : LineL2) x) = ∫ k, 𝓕⁻ (⇑ψ) k * u k := by
  have e := congrArg (fun T => T ψ) (Lp.fourierInv_toTemperedDistribution_eq u)
  simpa only [TemperedDistribution.fourierInv_apply, Lp.toTemperedDistribution_apply,
    smul_eq_mul, SchwartzMap.fourierInv_coe] using e.symm

theorem transform_pair {g : ℝ → ℂ} (hg : Integrable g) (ψ : 𝓢(ℝ, ℂ)) :
    (∫ x, ψ x * g x) = ∫ k, 𝓕⁻ (⇑ψ) k * 𝓕 g k := by
  have e := fourier_swap (𝓕⁻ ψ).integrable hg
  rw [← SchwartzMap.fourier_coe, FourierTransform.fourier_fourierInv_eq,
    SchwartzMap.fourierInv_coe] at e
  exact e

/-- The converse to Plancherel for an integrable function. -/
theorem memLp_of_fourier {g : ℝ → ℂ} (hg : Integrable g)
    (h : MemLp (𝓕 g) 2 volume) : MemLp g 2 volume := by
  let u : LineL2 := h.toLp _
  apply (Lp.memLp (𝓕⁻ u)).ae_eq
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp _).locallyIntegrable (by norm_num)) hg.locallyIntegrable
  intro φ hc hs
  let ψ := test hc hs
  simp only [Complex.real_smul]
  change (∫ x, ψ x * (𝓕⁻ u : LineL2) x) = ∫ x, ψ x * g x
  rw [inverse_pair, transform_pair hg ψ]
  apply integral_congr_ae
  filter_upwards [show ⇑u =ᵐ[volume] 𝓕 g from h.coeFn_toLp] with x hx
  rw [hx]

end Stacks.Sobolev
