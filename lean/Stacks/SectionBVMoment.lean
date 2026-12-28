-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Drum.Proofs.GaussianShift

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology Drum Real
open scoped ENNReal ContDiff RealInnerProductSpace

namespace Stacks.SectionBV

open Drum.GaussianShift ProbabilityTheory

variable {d : ℕ}

/-- The half moment of the exponential clock, via the substitution u = exp (-t). -/
theorem clock_half_moment : (∫ u, √(-log u) ∂uniform) = √π / 2 := by
  have him : (fun x : ℝ => exp (-x)) '' Ioi 0 = Ioo 0 1 := by
    ext u
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨exp_pos _, exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)⟩
    · rintro ⟨hu, hu'⟩
      exact ⟨-log u, neg_pos.mpr (log_neg hu hu'), by simp [exp_log hu]⟩
  have hderiv (x : ℝ) (_ : x ∈ Ioi (0 : ℝ)) :
      HasDerivWithinAt (fun t : ℝ => exp (-t)) (-exp (-x)) (Ioi 0) x := by
    simpa using ((hasDerivAt_id' x).neg.exp).hasDerivWithinAt (s := Ioi 0)
  have hsub := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv
    (fun _ _ _ _ h => neg_injective (exp_injective h)) (fun u => √(-log u))
  rw [him] at hsub
  rw [uniform, integral_Ioc_eq_integral_Ioo, hsub]
  simp_rw [abs_neg, abs_of_pos (exp_pos _), log_exp, neg_neg, smul_eq_mul, mul_comm (exp _),
    Real.sqrt_eq_rpow]
  have hg := integral_rpow_mul_exp_neg_rpow (p := 1) (q := 1 / 2) (by norm_num) (by norm_num)
  rw [div_one, div_one, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq] at hg
  simp only [Real.rpow_one, one_mul] at hg
  rw [hg, ← Real.sqrt_eq_rpow]
  ring

/-- Split the standard Gaussian density at zero, then evaluate the positive
half using the Gamma integral with quadratic exponent. -/
theorem gaussian_abs : (∫ x, |x| ∂gaussianReal 0 1) = 2 / √(2 * π) := by
  let f : ℝ → ℝ := fun x => |x| * exp (-(1/2) * x ^ 2)
  have hi : Integrable f := by
    simpa only [f, abs_mul, abs_of_pos (exp_pos _)] using
      (integrable_mul_exp_neg_mul_sq (show (0:ℝ) < 1 / 2 by norm_num)).abs
  have hp : (∫ x in Ioi 0, f x) = 1 := by
    have hg := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 1) (b := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
    rw [show -((1:ℝ) + 1) / 2 = -1 by norm_num,
      show ((1:ℝ) + 1) / 2 = 1 by norm_num, Real.Gamma_one, Real.rpow_neg_one] at hg
    norm_num [Real.rpow_two] at hg
    refine Eq.trans (setIntegral_congr_fun measurableSet_Ioi ?_) hg
    intro x hx
    simp [f, abs_of_pos (show 0 < x from hx)]
  have hn : (∫ x in Iic 0, f x) = 1 := by
    have heq : (∫ x in Iic 0, f x) = ∫ x in Ioi 0, f x := by
      simpa [f] using (integral_comp_neg_Ioi 0 f).symm
    exact heq.trans hp
  have hall : (∫ x, f x) = 2 := by
    rw [← integral_add_compl measurableSet_Ioi hi, compl_Ioi, hp, hn]
    norm_num
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  calc
    _ = ∫ x, (√(2 * π))⁻¹ * f x := by
      apply integral_congr_ae
      filter_upwards with x
      simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul, f,
        show -x ^ 2 / 2 = -(1/2) * x ^ 2 by ring]
      ring
    _ = _ := by rw [integral_const_mul, hall, div_eq_mul_inv, mul_comm]

theorem normal_projection {n : Euc d} (hn : ‖n‖ = 1) :
    (∫ x, |⟪x,n⟫| ∂normal d) = 2 / √(2 * π) := by
  let L : StrongDual ℝ (Euc d) := innerSL ℝ n
  have hmap : (normal d).map L = gaussianReal 0 1 := by
    rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian, variance_dual_stdGaussian]
    simp [L, innerSL_apply_norm, hn]
  rw [← gaussian_abs, ← hmap, integral_map_of_stronglyMeasurable L.continuous.measurable
    continuous_abs.stronglyMeasurable]
  simp [L, real_inner_comm n]

/-- Every unit projection in the section plane has the same absolute first moment. -/
theorem projection_moment {e n : Euc d} (hn : ‖n‖ = 1) (hperp : ⟪n,e⟫ = 0) :
    (∫ z, |⟪z,n⟫| ∂law e) = √(scale d) := by
  have ha : (∫ u, amplitude d u ∂uniform) = √(2 * scale d) * (√π / 2) := by
    have hs := scale_pos d
    simp_rw [amplitude, sqrt_mul (show 0 ≤ 2 * scale d by positivity)]
    rw [integral_const_mul, clock_half_moment]
  rw [law, integral_map_of_stronglyMeasurable (sample_measurable e)
    (show Continuous (fun z => |⟪z,n⟫|) by fun_prop).stronglyMeasurable]
  have hsample (p : ℝ × Euc d) :
      |⟪sample e p,n⟫| = amplitude d p.1 * |⟪p.2,n⟫| := by
    rw [sample, real_inner_smul_left, transverse_adj, transverse, hperp, zero_smul,
      sub_zero, abs_mul, abs_of_nonneg (show 0 ≤ amplitude d p.1 from sqrt_nonneg _)]
  simp_rw [hsample]
  rw [joint, integral_prod_mul (amplitude d) (fun x => |⟪x,n⟫|), ha, normal_projection hn,
    sqrt_mul (by norm_num : (0:ℝ) ≤ 2), sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  field_simp

end Stacks.SectionBV
end
