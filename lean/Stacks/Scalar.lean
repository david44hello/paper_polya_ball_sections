-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.ScalarDensity
public import Stacks.ScalarOutside

@[expose] public section

noncomputable section

open Real MeasureTheory Set

namespace Stacks.Scalar

/-! Lemma B3.2. The measure in the conclusion is the sum of the specified
pushforward and point mass, and W uses the three original Fourier integrals. -/

/-- Continuous part before pushing forward by the fourth power. -/
def densityMeasure : Measure ℝ :=
  (volume.restrict (Ioo (0:ℝ) (3/5))).withDensity (fun u => ENNReal.ofReal (8.6*u^2))

def rho : Measure ℝ :=
  densityMeasure.map (fun u : ℝ => u^4) + ENNReal.ofReal 4.9 • Measure.dirac (1/2)

/-- Integration formula for the specific scalar multiplier, including v = 0. -/
theorem rho_eval {v : ℝ} (hv : 0 ≤ v) :
    (∫ r : ℝ, v / (v + r) ∂rho) = mixture v := by
  rcases hv.eq_or_lt with rfl | hv
  · simp [mixture]
  have hg : Measurable (fun r : ℝ => v / (v+r)) := by fun_prop
  have hm : Measurable (fun u : ℝ => u^4) := by fun_prop
  have hd : Measurable (fun u : ℝ => ENNReal.ofReal (8.6*u^2)) := by fun_prop
  have hfin : ∀ᵐ u ∂volume.restrict (Ioo (0:ℝ) (3/5)), ENNReal.ofReal (8.6*u^2) < ⊤ :=
    Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)
  have hreal (u : ℝ) : (ENNReal.ofReal (8.6*u^2)).toReal = 8.6*u^2 :=
    ENNReal.toReal_ofReal (by positivity)
  have h₁ : Integrable (fun r : ℝ => v / (v+r)) (densityMeasure.map (fun u => u^4)) := by
    rw [integrable_map_measure hg.aestronglyMeasurable hm.aemeasurable, densityMeasure,
      integrable_withDensity_iff_integrable_smul' hd hfin]
    simp only [Function.comp_apply, hreal, smul_eq_mul]
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le
      (by norm_num : (0:ℝ) ≤ 3/5)).mp (density_integrable hv)
  have h₂ : Integrable (fun r : ℝ => v / (v+r))
      (ENNReal.ofReal 4.9 • Measure.dirac (1/2)) :=
    (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top
  rw [rho, integral_add_measure h₁ h₂, integral_map hm.aemeasurable hg.aestronglyMeasurable,
    densityMeasure, integral_withDensity_eq_integral_toReal_smul hd hfin, integral_smul_measure,
    integral_dirac, ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 4.9)]
  unfold mixture
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 3/5), integral_Ioc_eq_integral_Ioo]
  simp only [hreal, smul_eq_mul, mul_div_assoc]

theorem coefficient_bound {x : ℝ} (hx : 0 ≤ x) :
    2*√2/π * Q x + 40/9 * factor x - 5*√x ≤ D (√x) := by
  have hc : 2*√2/π ≤ 0.9005 := by
    rw [div_le_iff₀ pi_pos]
    linarith [sqrt_two_upper, pi_gt_d6]
  have hq : 0 ≤ Q x := by unfold Q; positivity
  have h := mul_le_mul_of_nonneg_right hc hq
  unfold D
  rw [show (√x)^4 = x^2 by rw [show 4 = 2*2 by norm_num, pow_mul, sq_sqrt hx], sq_sqrt hx]
  unfold Q factor at *
  linarith [sq_nonneg x]

/-- The pointwise majorant, valid also at the two endpoints. -/
theorem W_bound {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 2) :
    W x / (π/2) ≤ (√x)^3 * D (√x) := by
  have hi := inside_bound hx hx'
  have ho := (outside_bound hx hx').2
  have h : W x ≤ √2*(√x)^3 * Q x - (5*π/2)*x^2 +
      (5*π/(3*√2))*((4*√2/3)*(√x)^3*factor x) := by
    unfold W
    exact add_le_add (le_sub_iff_add_le.mpr hi) (mul_le_mul_of_nonneg_left ho (by positivity))
  refine (div_le_div_of_nonneg_right h (show 0 ≤ π/2 by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (coefficient_bound hx)
    (show 0 ≤ (√x)^3 by positivity))
  apply le_of_eq
  rw [show x^2 = (√x)^4 by rw [show 4 = 2*2 by norm_num, pow_mul, sq_sqrt hx]]
  field_simp
  ring

theorem W_le_at_two {x : ℝ} (hx : 2 ≤ x) : W x ≤ W 2 := by
  unfold W
  rw [(inside_constant hx).1, (inside_constant hx).2]
  gcongr
  exact outside_decreases hx

theorem scalar_interval {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 2) :
    W x / (π/2) ≤ mixture (x^2) := by
  refine (W_bound hx hx').trans ?_
  rcases hx.eq_or_lt with rfl | hp
  · simp [mixture]
  have h : √x ≤ 3/2 := by nlinarith [sq_sqrt hx]
  rw [show x^2 = (√x)^4 by rw [show 4 = 2*2 by norm_num, pow_mul, sq_sqrt hx]]
  exact mixture_bound (sqrt_pos.mpr hp) h

/-- Lemma B3.2 in the form with the density and atom written out. -/
theorem scalar_expanded {x : ℝ} (hx : 0 ≤ x) : W x / (π/2) ≤ mixture (x^2) := by
  rcases le_total x 2 with h | h
  · exact scalar_interval hx h
  · exact (div_le_div_of_nonneg_right (W_le_at_two h) (by positivity)).trans
      ((scalar_interval (by norm_num : (0:ℝ) ≤ 2) le_rfl).trans
        (mixture_mono (by norm_num) (by nlinarith)))

/-- Lemma B3.2. -/
theorem scalar {x : ℝ} (hx : 0 ≤ x) :
    W x / (π/2) ≤ ∫ r : ℝ, x^2 / (x^2+r) ∂rho := by
  rw [rho_eval (sq_nonneg x)]
  exact scalar_expanded hx

end Stacks.Scalar

