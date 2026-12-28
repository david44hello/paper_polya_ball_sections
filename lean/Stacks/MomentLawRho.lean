-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.Moment
public import Stacks.Scalar

@[expose] public section
noncomputable section

open MeasureTheory Real Set
open scoped ENNReal

namespace Stacks.Moment

open Stacks.Scalar

/-- Both parts of the scale mixture are carried by (0, 1/2]. -/
theorem rho_ae : ∀ᵐ r ∂rho, 0 < r ∧ r ≤ 1/2 := by
  rw [rho, ae_add_measure_iff]
  constructor
  · rw [ae_map_iff (by fun_prop) measurableSet_Ioc, densityMeasure,
      ae_withDensity_iff (by fun_prop)]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    intro _
    exact ⟨pow_pos hu.1 _, (pow_le_pow_left₀ hu.1.le hu.2.le 4).trans (by norm_num)⟩
  · apply Measure.ae_smul_measure
    rw [ae_dirac_eq]
    norm_num

theorem rho_ae_pos : ∀ᵐ r ∂rho, 0 < r :=
  rho_ae.mono fun _ hr => hr.1

/-- Evaluate a moment when the density times the pulled-back integrand is
a monomial. This also handles a singularity at zero, outside the open interval. -/
theorem rho_monomial (f : ℝ → ℝ) (hf : Measurable f) (n : ℕ)
    (he : ∀ u ∈ Ioo (0 : ℝ) (3/5), 8.6 * u^2 * f (u^4) = 8.6 * u^n) :
    Integrable f rho ∧ (∫ r, f r ∂rho) =
      8.6 * ((3/5)^(n+1) / ((n : ℝ) + 1)) + 4.9 * f (1/2) := by
  have hm : Measurable (fun u : ℝ => u^4) := by fun_prop
  have hd : Measurable (fun u : ℝ => ENNReal.ofReal (8.6 * u^2)) := by fun_prop
  have hfin : ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) (3/5)), ENNReal.ofReal (8.6 * u^2) < ⊤ :=
    Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)
  have hreal (u : ℝ) : (ENNReal.ofReal (8.6 * u^2)).toReal = 8.6 * u^2 :=
    ENNReal.toReal_ofReal (by positivity)
  have hcont : Continuous (fun u : ℝ => 8.6 * u^n) := by fun_prop
  have hI : (0 : ℝ) ≤ 3/5 := by norm_num
  have h₁ : Integrable f (densityMeasure.map (fun u => u^4)) := by
    rw [integrable_map_measure hf.aestronglyMeasurable hm.aemeasurable, densityMeasure,
      integrable_withDensity_iff_integrable_smul' hd hfin]
    simp only [Function.comp_apply, hreal, smul_eq_mul]
    apply ((intervalIntegrable_iff_integrableOn_Ioo_of_le hI).mp
      (hcont.intervalIntegrable _ _)).congr
    exact ae_restrict_of_forall_mem measurableSet_Ioo fun u hu => (he u hu).symm
  have h₂ : Integrable f (ENNReal.ofReal 4.9 • Measure.dirac (1/2)) :=
    (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top
  refine ⟨integrable_add_measure.mpr ⟨h₁, h₂⟩, ?_⟩
  rw [rho, integral_add_measure h₁ h₂, integral_map hm.aemeasurable hf.aestronglyMeasurable,
    densityMeasure, integral_withDensity_eq_integral_toReal_smul hd hfin, integral_smul_measure,
    integral_dirac, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 4.9)]
  simp only [hreal, smul_eq_mul]
  rw [setIntegral_congr_fun measurableSet_Ioo (show EqOn
    (fun u : ℝ => 8.6 * u^2 * f (u^4)) (fun u => 8.6 * u^n) _ from he),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hI,
    intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero]

theorem rho_unit :
    Integrable (fun _ : ℝ => (1 : ℝ)) rho ∧ rho.real univ = 5.5192 := by
  have h := rho_monomial (fun _ => 1) measurable_const 2 (by intros; simp)
  exact ⟨h.1, by simpa only [integral_const, smul_eq_mul, mul_one,
    show (8.6 * ((3/5)^(2+1) / (((2 : ℕ) : ℝ) + 1)) + 4.9 : ℝ) = 5.5192 by norm_num]
    using h.2⟩

instance rho_finite : IsFiniteMeasure rho :=
  (integrable_const_iff.mp rho_unit.1).resolve_left one_ne_zero

theorem rho_mass : rho.real univ = 5.5192 := rho_unit.2

theorem rho_univ : rho univ = ENNReal.ofReal 5.5192 := by
  rw [← rho_mass, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem sqrt_fourth (u : ℝ) : √(u^4) = u^2 := by
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sqrt_sq (sq_nonneg u)]

theorem rho_inv_scale :
    Integrable (fun r : ℝ => (√r)⁻¹) rho ∧ (∫ r, (√r)⁻¹ ∂rho) = mMinus := by
  have h := rho_monomial (fun r => (√r)⁻¹) (by fun_prop) 0 (by
    intro u hu
    have hu' := hu.1
    rw [sqrt_fourth, pow_zero]
    field_simp)
  refine ⟨h.1, h.2.trans ?_⟩
  rw [one_div (2 : ℝ), Real.sqrt_inv, inv_inv]
  unfold mMinus
  norm_num

theorem rho_scale :
    Integrable (fun r : ℝ => √r) rho ∧ (∫ r, √r ∂rho) = mPlus := by
  have h := rho_monomial (fun r => √r) (by fun_prop) 4 (by
    intro u _
    rw [sqrt_fourth]
    ring)
  refine ⟨h.1, h.2.trans ?_⟩
  rw [one_div (2 : ℝ), Real.sqrt_inv]
  unfold mPlus
  push_cast
  ring

end Stacks.Moment
end
