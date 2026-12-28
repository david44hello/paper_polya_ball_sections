-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.Paley
public import Stacks.ProfileRapid
public import Drum.Proofs.Axial
public import Stacks.Ball
public import Stacks.SolidDecay

@[expose] public noncomputable section
open Drum MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace FourierTransform
namespace Stacks.Solid
open Stationary

variable {n : ℕ} {a R : ℝ} {F : ℂ → ℂ}

/-- Differentiating in the scaled direction inserts one more copy of
the linear factor, with the Fourier convention contributing -2πi. -/
theorem wave_deriv (ha : 0 < a) (hf : Radial.Fast R F)
    (c u : Euc n) (l : ℕ) (x : Euc n) :
    fderiv ℝ (𝓕 (wave a c u l F)) x ((2*π/a) • u) =
      -(2 * π * Complex.I) * 𝓕 (wave a c u (l+1) F) x := by
  have hi := wave_integrable ha hf c u l
  have hm := wave_moment ha hf c u l
  have hd : Integrable (VectorFourier.fourierSMulRight (innerSL ℝ) (wave a c u l F)) := by
    apply (hm.const_mul (2 * π * ‖innerSL ℝ (E := Euc n)‖)).mono'
      hi.aestronglyMeasurable.fourierSMulRight
    refine ae_of_all _ fun ξ => ?_
    exact (VectorFourier.norm_fourierSMulRight_le _ _ _).trans_eq (mul_assoc _ _ _)
  rw [Real.fderiv_fourier hi hm, Real.fourier_continuousLinearMap_apply hd,
    Real.fourier_eq', Real.fourier_eq', ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  simp only [VectorFourier.fourierSMulRight_apply, innerSL_apply_apply ℝ,
    Complex.real_smul, smul_eq_mul, wave, real_inner_smul_right,
    real_inner_comm u ξ, pow_succ]
  push_cast
  ring

theorem wave_step (ha : 0 < a) (hf : Radial.Fast R F)
    (c u : Euc n) (l : ℕ) (x : Euc n)
    (hz : 𝓕 (wave a c u l F) =ᶠ[𝓝 x] fun _ => 0) :
    𝓕 (wave a c u (l+1) F) x = 0 := by
  have h := wave_deriv ha hf c u l x
  rw [hz.fderiv_eq, fderiv_const_apply] at h
  change (0 : ℂ) = _ at h
  have hne : -(2 * π * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  exact (mul_eq_zero.mp h.symm).resolve_left hne

end Stacks.Solid
