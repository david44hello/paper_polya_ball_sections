-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.EvenArcsine

@[expose] public section

noncomputable section

namespace Stacks.Even

open MeasureTheory Set Filter Polynomial
open scoped Topology Real ContDiff

/-! ### Cauchy transform of the arcsine measure

Vary the dilation t in the denominator z − tx. An integration by parts in x
gives a first order equation for the transform. Its squared form needs no
choice of square-root branch. -/

variable {R : ℝ} {z : ℂ}

theorem denominator_ne (hz : 0 < z.im) (t x : ℝ) :
    z - (t : ℂ) * x ≠ 0 := by
  intro he
  have := congrArg Complex.im he
  simp at this
  exact hz.ne' this

def kernel (R : ℝ) (z : ℂ) (t x : ℝ) : ℂ :=
  (arcsine R x : ℂ) / (z - (t : ℂ) * x)

def kernelD (R : ℝ) (z : ℂ) (t x : ℝ) : ℂ :=
  (arcsine R x : ℂ) * x / (z - (t : ℂ) * x) ^ 2

def transform (R : ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  ∫ x in Ioo (-R) R, kernel R z t x

theorem kernel_integrable (hR : 0 < R) (hz : 0 < z.im) (t : ℝ) :
    IntegrableOn (kernel R z t) (Ioo (-R) R) := by
  have hi : IntegrableOn (fun x => (arcsine R x : ℂ)) (Ioo (-R) R) :=
    (arcsine_integrable hR).ofReal
  have hc : Continuous (fun x : ℝ => (z - (t : ℂ) * x)⁻¹) :=
    Continuous.inv₀ (by fun_prop) (denominator_ne hz t)
  unfold kernel
  simp only [div_eq_mul_inv]
  exact hi.mul_continuousOn_of_subset hc.continuousOn measurableSet_Ioo isCompact_Icc
    Ioo_subset_Icc_self

theorem kernelD_integrable (hR : 0 < R) (hz : 0 < z.im) (t : ℝ) :
    IntegrableOn (kernelD R z t) (Ioo (-R) R) := by
  have hi : IntegrableOn (fun x => (arcsine R x : ℂ)) (Ioo (-R) R) :=
    (arcsine_integrable hR).ofReal
  have hc : Continuous (fun x : ℝ => (x : ℂ) / (z - (t : ℂ) * x) ^ 2) :=
    Continuous.div (by fun_prop) (by fun_prop) (fun x => pow_ne_zero _ (denominator_ne hz t x))
  unfold kernelD
  simp only [mul_div_assoc]
  exact hi.mul_continuousOn_of_subset hc.continuousOn measurableSet_Ioo isCompact_Icc
    Ioo_subset_Icc_self

theorem kernel_deriv (hz : 0 < z.im) (R t x : ℝ) :
    HasDerivAt (fun u => kernel R z u x) (kernelD R z t x) t := by
  unfold kernel kernelD
  convert (hasDerivAt_const t (arcsine R x : ℂ)).fun_div
    (((hasDerivAt_id' t).ofReal_comp.mul_const (x : ℂ)).const_sub z)
    (denominator_ne hz t x) using 1
  simp

theorem transform_deriv (hR : 0 < R) (hz : 0 < z.im) (t : ℝ) :
    HasDerivAt (transform R z) (∫ x in Ioo (-R) R, kernelD R z t x) t := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := kernel R z) (F' := kernelD R z)
    (bound := fun x => ‖arcsine R x‖ * R / z.im ^ 2)
    (s := univ) univ_mem
    (.of_forall fun u => (kernel_integrable hR hz u).aestronglyMeasurable)
    (kernel_integrable hR hz t) (kernelD_integrable hR hz t).aestronglyMeasurable ?_
    (((arcsine_integrable hR).norm.mul_const R).div_const _)
    (.of_forall fun x u _ => kernel_deriv hz R u x)).2
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx u _
  have hden : z.im ≤ ‖z - (u : ℂ) * x‖ := by
    simpa using Complex.im_le_norm (z - (u : ℂ) * x)
  rw [kernelD, norm_div, norm_pow, norm_mul, Complex.norm_real, Complex.norm_real]
  exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (show ‖x‖ ≤ R from
    (Real.norm_eq_abs x).trans_le (abs_lt.mpr hx).le) (norm_nonneg _))
    (by positivity) (pow_le_pow_left₀ hz.le hden _)

theorem semicircle_deriv {x : ℝ} (hx : x ∈ Ioo (-R) R) :
    HasDerivAt (fun y => Real.sqrt (R ^ 2 - y ^ 2)) (-x * arcsine R x) x := by
  have hp : 0 < R ^ 2 - x ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hx.2) (sub_pos.mpr hx.1)]
  convert (((hasDerivAt_id' x).pow 2).const_sub (R ^ 2)).sqrt hp.ne' using 1
  simp [arcsine]
  ring

/-- The numerator vanishes at both endpoints. -/
def primitive (R : ℝ) (z : ℂ) (t x : ℝ) : ℂ :=
  -z * ((Real.sqrt (R ^ 2 - x ^ 2) : ℂ) / (z - (t : ℂ) * x))

theorem primitive_deriv (hz : 0 < z.im) (t : ℝ) {x : ℝ} (hx : x ∈ Ioo (-R) R) :
    HasDerivAt (primitive R z t)
      ((z ^ 2 - (t : ℂ) ^ 2 * R ^ 2) * kernelD R z t x -
        (t : ℂ) * R ^ 2 * kernel R z t x) x := by
  have he : (Real.sqrt (R ^ 2 - x ^ 2) : ℂ) =
      ((R : ℂ) ^ 2 - (x : ℂ) ^ 2) * (arcsine R x : ℂ) := by
    have hs := (Real.sqrt_pos.mpr (show 0 < R ^ 2 - x ^ 2 by
      nlinarith [mul_pos (sub_pos.mpr hx.2) (sub_pos.mpr hx.1)]))
    norm_cast
    rw [arcsine, ← div_eq_mul_one_div, eq_div_iff hs.ne', ← pow_two,
      Real.sq_sqrt (by nlinarith [mul_pos (sub_pos.mpr hx.2) (sub_pos.mpr hx.1)])]
  have hd := ((semicircle_deriv hx).ofReal_comp.fun_div
    (((hasDerivAt_id' x).ofReal_comp.const_mul (t : ℂ)).const_sub z)
    (denominator_ne hz t x)).const_mul (-z)
  convert hd using 1 <;> try rfl
  simp only [kernel, kernelD, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_one, he]
  have hn := denominator_ne hz t x
  field_simp
  ring

theorem transform_ode (hR : 0 < R) (hz : 0 < z.im) (t : ℝ) :
    (z ^ 2 - (t : ℂ) ^ 2 * R ^ 2) * (∫ x in Ioo (-R) R, kernelD R z t x) -
      (t : ℂ) * R ^ 2 * transform R z t = 0 := by
  have hle : -R ≤ R := by linarith
  have hc : Continuous (primitive R z t) :=
    continuous_const.mul (Continuous.div (by fun_prop) (by fun_prop) (denominator_ne hz t))
  have hi := ((kernelD_integrable hR hz t).const_mul
    (z ^ 2 - (t : ℂ) ^ 2 * (R : ℂ) ^ 2)).sub
    ((kernel_integrable hR hz t).const_mul ((t : ℂ) * (R : ℂ) ^ 2))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle hc.continuousOn
    (fun _ hx => primitive_deriv hz t hx)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mpr (by
      rw [IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact hi))
  rw [intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo,
    integral_sub ((kernelD_integrable hR hz t).const_mul _)
      ((kernel_integrable hR hz t).const_mul _),
    integral_const_mul, integral_const_mul] at he
  simpa [transform, primitive] using he

/-- Squared Cauchy transform with unnormalised mass π. -/
theorem transform_square (hR : 0 < R) (hz : 0 < z.im) :
    (z ^ 2 - (R : ℂ) ^ 2) * transform R z 1 ^ 2 = (π : ℂ) ^ 2 := by
  let F := fun t : ℝ => (z ^ 2 - (t : ℂ) ^ 2 * R ^ 2) * transform R z t ^ 2
  have hF (t : ℝ) : HasDerivAt F 0 t := by
    have ht := ((((hasDerivAt_id' t).ofReal_comp.pow 2).mul_const ((R : ℂ) ^ 2)).const_sub
      (z ^ 2)).mul ((transform_deriv hR hz t).pow 2)
    convert ht using 1
    simp only [Complex.ofReal_one, Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.pow_apply]
    linear_combination -2 * transform R z t * transform_ode hR hz t
  have he := is_const_of_deriv_eq_zero (fun t => (hF t).differentiableAt)
    (fun t => (hF t).deriv) 1 0
  have hm : (∫ x in Ioo (-R) R, arcsine R x) = π := by
    simpa [moment] using arcsine_mass hR
  have h0 : transform R z 0 = (π : ℂ) / z := by
    simp [transform, kernel, integral_div, integral_complex_ofReal, hm]
  have hn : z ≠ 0 := fun h => by simp [h] at hz
  simpa [F, h0, div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hn)] using he

end Stacks.Even
end
