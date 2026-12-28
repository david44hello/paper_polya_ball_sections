-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.Paley
public import Stacks.ProfileRapid
public import Drum.Proofs.Axial
public import Stacks.Ball

@[expose] public noncomputable section
open Drum MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace FourierTransform
namespace Stacks.Solid
open Stationary

def wave {n : ℕ} (a : ℝ) (c u : Euc n) (l : ℕ) (F : ℂ → ℂ) (ξ : Euc n) : ℂ :=
  Complex.exp ((-2 * π * ⟪c,ξ⟫ : ℝ) * Complex.I) *
    (⟪u,(2*π/a : ℝ) • ξ⟫ : ℝ)^l * F ((‖(2*π/a : ℝ) • ξ‖^2 : ℝ) : ℂ)

variable {n : ℕ} {a R : ℝ} {F : ℂ → ℂ}

theorem wave_continuous (hf : Radial.Fast R F) (a : ℝ) (c u : Euc n) (l : ℕ) :
    Continuous (wave a c u l F) := by
  have hc := hf.entire.continuous
  unfold wave
  fun_prop

/-- The scaled frequency absorbs both the polynomial and the extra moment. -/
theorem wave_bound (a : ℝ) (c u : Euc n) (l m : ℕ) (F : ℂ → ℂ) (ξ : Euc n) :
    ‖(2*π/a) • ξ‖^m * ‖wave a c u l F ξ‖ ≤
      ‖u‖^l * ((1 + ‖(2*π/a) • ξ‖)^(m+l) * ‖F ((‖(2*π/a) • ξ‖^2 : ℝ) : ℂ)‖) := by
  simp only [wave, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
    Complex.norm_real, norm_pow, Real.norm_eq_abs]
  let y := (2*π/a) • ξ
  calc
    _ ≤ (1 + ‖y‖)^m * ((‖u‖ * (1 + ‖y‖))^l * ‖F ((‖y‖^2 : ℝ) : ℂ)‖) := by
      have hy : ‖y‖ ≤ 1 + ‖y‖ := le_add_of_nonneg_left zero_le_one
      have hu := (abs_real_inner_le_norm u y).trans
        (mul_le_mul_of_nonneg_left hy (norm_nonneg u))
      gcongr
    _ = _ := by rw [mul_pow, pow_add]; ring

theorem scaled_moment (ha : 0 < a) (hf : Radial.Fast R F) (c u : Euc n) (l m : ℕ) :
    Integrable (fun ξ => ‖(2*π/a) • ξ‖^m * ‖wave a c u l F ξ‖) := by
  have hi := hf.polynomial (μ := volume) (a := fun y : Euc n => ‖y‖^2)
    (by fun_prop) (fun _ => le_rfl) (m+l)
  have hc := wave_continuous hf a c u l
  apply ((hi.comp_smul (by positivity : 2*π/a ≠ 0)).const_mul (‖u‖^l)).mono' (by fun_prop)
  refine ae_of_all _ fun ξ => ?_
  rw [Real.norm_of_nonneg (by positivity)]
  exact wave_bound a c u l m F ξ

theorem wave_integrable (ha : 0 < a) (hf : Radial.Fast R F) (c u : Euc n) (l : ℕ) :
    Integrable (wave a c u l F) := by
  apply (integrable_norm_iff (wave_continuous hf a c u l).aestronglyMeasurable).mp
  simpa only [pow_zero, one_mul] using scaled_moment ha hf c u l 0

theorem wave_moment (ha : 0 < a) (hf : Radial.Fast R F) (c u : Euc n) (l : ℕ) :
    Integrable (fun ξ => ‖ξ‖ * ‖wave a c u l F ξ‖) := by
  refine ((scaled_moment ha hf c u l 1).const_mul (2*π/a)⁻¹).congr
    (ae_of_all _ fun ξ => ?_)
  dsimp only
  rw [pow_one, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2*π/a),
    ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

theorem wave_energy (ha : 0 < a) (hf : Radial.Fast R F) (c u : Euc n) (l : ℕ) :
    Integrable (fun ξ => ‖(2*π) • ξ‖^2 * ‖wave a c u l F ξ‖^2) := by
  have hi := hf.squared (μ := volume) (a := fun y : Euc n => ‖y‖^2)
    (by fun_prop) (fun _ => le_rfl) ((1+l)*2)
  have hc := wave_continuous hf a c u l
  apply ((hi.comp_smul (by positivity : 2*π/a ≠ 0)).const_mul
    ((a * ‖u‖^l)^2)).mono' (by fun_prop)
  refine ae_of_all _ fun ξ => ?_
  have he : ‖(2*π) • ξ‖ = a * ‖(2*π/a) • ξ‖ := by
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos Real.two_pi_pos, abs_of_pos (by positivity : 0 < 2*π/a),
      ← mul_assoc, mul_div_cancel₀ _ ha.ne']
  rw [Real.norm_of_nonneg (by positivity), he, ← mul_pow, pow_mul, ← mul_pow,
    ← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [mul_assoc, mul_assoc a]
  simpa only [pow_one] using
    mul_le_mul_of_nonneg_left (wave_bound a c u l 1 F ξ) ha.le

end Stacks.Solid
