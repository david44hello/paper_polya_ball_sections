-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.ScalarBounds

@[expose] public section

noncomputable section

open Real MeasureTheory Set

namespace Stacks.Scalar

open Filter Topology

/-- Normalized primitive for the continuous part of the measure. -/
def primitive (t : ℝ) : ℝ :=
  (arctan (√2*t + 1) + arctan (√2*t - 1)) / (2 * √2) +
    (log (t^2 - √2*t + 1) - log (t^2 + √2*t + 1)) / (4 * √2)

theorem factors_pos (t : ℝ) :
    0 < t^2 - √2*t + 1 ∧ 0 < t^2 + √2*t + 1 := by
  constructor
  · nlinarith [sq_nonneg (t - √2/2), sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  · nlinarith [sq_nonneg (t + √2/2), sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

set_option maxHeartbeats 600000 in
theorem primitive_deriv (t : ℝ) : HasDerivAt primitive (t^2 / (1 + t^4)) t := by
  obtain ⟨hm, hp⟩ := factors_pos t
  have ht := hasDerivAt_id' t
  have h := ht.const_mul (√2)
  have hs := sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  unfold primitive
  convert ((((h.add_const 1).arctan.add (h.sub_const 1).arctan).div_const (2*√2)).add
    ((((((ht.pow 2).sub h).add_const 1).log hm.ne').sub
    ((((ht.pow 2).add h).add_const 1).log hp.ne')).div_const (4*√2))) using 1
  dsimp only [Pi.pow_apply, Pi.add_apply, Pi.sub_apply]
  rw [show 1 + (√2*t+1)^2 = 2*(t^2 + √2*t + 1) by linear_combination t^2 * hs,
      show 1 + (√2*t-1)^2 = 2*(t^2 - √2*t + 1) by linear_combination t^2 * hs]
  field_simp [hm.ne', hp.ne']
  ring_nf
  have h₁ : 0 < 1 + t * √2 + t ^ 2 := by linarith
  have h₂ : 0 < 1 - t * √2 + t ^ 2 := by linarith
  field_simp [h₁.ne', h₂.ne']
  linear_combination -16 * t^4 * √2 * hs

theorem primitive_zero : primitive 0 = 0 := by simp [primitive]

theorem primitive_limit : Tendsto primitive atTop (𝓝 (π / (2 * √2))) := by
  have ht : Tendsto (fun t : ℝ => √2*t) atTop atTop :=
    tendsto_id.const_mul_atTop (by positivity)
  have ha : Tendsto arctan atTop (𝓝 (π/2)) := tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
  have h₁ := ha.comp (tendsto_atTop_add_const_right _ 1 ht)
  have h₂ := ha.comp (tendsto_atTop_add_const_right _ (-1) ht)
  have h₃ : Tendsto (fun t : ℝ => log (t^2 - √2*t + 1) - log (t^2 + √2*t + 1))
      atTop (𝓝 0) := by
    let g := fun s : ℝ => log ((1 - √2*s + s^2) / (1 + √2*s + s^2))
    have hc : ContinuousAt g 0 := by
      unfold g
      fun_prop (disch := norm_num)
    have hg := hc.tendsto.comp (tendsto_inv_atTop_zero (𝕜 := ℝ))
    rw [show g 0 = 0 by simp [g]] at hg
    apply hg.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht'
    obtain ⟨hm, hp⟩ := factors_pos t
    dsimp [g]
    rw [← log_div hm.ne' hp.ne']
    congr 1
    have hn : 1 + √2*t⁻¹ + (t⁻¹)^2 ≠ 0 := by positivity
    field_simp
  have H := ((h₁.add h₂).div_const (2*√2)).add (h₃.div_const (4*√2))
  unfold primitive
  simpa [Function.comp_def, sub_eq_add_neg] using H

/-- Add an upper bound on the omitted tail to the primitive. The sum
is decreasing and tends to the complete integral at infinity. -/
def corrected (t : ℝ) : ℝ := primitive t + (1/t - 1/(5*t*(1+t^4)))

theorem corrected_deriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt corrected (-4 / (5*t^2*(1+t^4)^2)) t := by
  have h := hasDerivAt_id' t
  unfold corrected
  convert (primitive_deriv t).add (((hasDerivAt_const t (1:ℝ)).div h ht.ne').sub
    ((hasDerivAt_const t (1:ℝ)).div ((h.const_mul 5).mul
    ((h.pow 4).const_add 1)) (by dsimp; positivity))) using 1
  dsimp only [Pi.pow_apply, Pi.mul_apply]
  field_simp
  ring

theorem primitive_lower {t : ℝ} (ht : 0 < t) :
    π / (2 * √2) ≤ corrected t := by
  have hd : DifferentiableOn ℝ corrected (Ioi 0) :=
    fun _ hx => (corrected_deriv hx).differentiableAt.differentiableWithinAt
  have hanti : AntitoneOn corrected (Ioi 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi _) hd.continuousOn
    · rwa [interior_Ioi]
    rw [interior_Ioi]
    intro x hx
    rw [(corrected_deriv hx).deriv]
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
  have hTop : Tendsto (fun x : ℝ => 5*x*(1+x^4)) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop)
    filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    dsimp
    nlinarith [show 0 ≤ x^5 by positivity]
  have hlim : Tendsto corrected atTop (𝓝 (π / (2 * √2))) := by
    unfold corrected
    simpa [one_div] using primitive_limit.add
      ((tendsto_inv_atTop_zero (𝕜 := ℝ)).sub hTop.inv_tendsto_atTop)
  apply le_of_tendsto hlim
  filter_upwards [eventually_ge_atTop t] with x hx
  exact hanti ht (ht.trans_le hx) hx

/-- Evaluate the truncated density after rescaling the integration variable by z. -/
theorem mixture_eval {z : ℝ} (hz : 0 < z) :
    mixture (z^4) =
      8.6*z^3 * primitive ((3/5)/z) + 4.9*z^4 / (z^4 + 1/2) := by
  let F := fun u : ℝ => 8.6*z^3 * primitive (u/z)
  have hd (u : ℝ) : HasDerivAt F (8.6 * u^2 * (z^4 / (z^4 + u^4))) u := by
    unfold F
    convert ((primitive_deriv (u/z)).comp u ((hasDerivAt_id' u).div_const z)).const_mul
      (8.6*z^3) using 1
    · rfl
    field_simp
  unfold mixture
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
    (density_integrable (by positivity))]
  simp [F, primitive_zero]

def correction (v : ℝ) : ℝ :=
  -8.6 / (3/5) + 8.6 / (5*(3/5)) * v / ((3/5)^4 + v) + 4.9 / (1/2 + v)

/-- After clearing denominators, the difference from -5 is a quadratic.
Its negative quadratic term is controlled by v² ≤ v/16. -/
theorem correction_lower {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1/16) :
    -5 ≤ correction v := by
  have h : 0 ≤ v*(1/16 - v) := mul_nonneg hv (sub_nonneg.mpr hv')
  unfold correction
  field_simp
  linarith

theorem sqrt_two_upper : √2 < 1.41422 := by
  nlinarith [sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

theorem beta_lower : 9.55 ≤ 8.6 * (π / (2*√2)) := by
  field_simp
  linarith [pi_gt_d6, sqrt_two_upper]

theorem small_bound {z : ℝ} (hz : 0 < z) (hz' : z ≤ 1/2) :
    z^3 * D z ≤ mixture (z^4) := by
  have hq : z^4 ≤ 1/16 := by
    convert pow_le_pow_left₀ hz.le hz' 4 using 1
    norm_num
  have hD : D z ≤ 9.55 - 5*z := by
    unfold D
    nlinarith [show z^2 ≤ (1/2:ℝ)^2 from pow_le_pow_left₀ hz.le hz' 2,
      mul_nonneg (sq_nonneg z) (sub_nonneg.mpr (pow_le_pow_left₀ hz.le hz' 2))]
  have h := primitive_lower (t := (3/5)/z) (by positivity)
  calc
    _ ≤ z^3 * (9.55 - 5*z) := mul_le_mul_of_nonneg_left hD (by positivity)
    _ = z^3 * 9.55 + z^4 * (-5) := by ring
    _ ≤ z^3 * (8.6 * corrected ((3/5)/z)) + z^4 * correction (z^4) := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left
          (beta_lower.trans (mul_le_mul_of_nonneg_left h (by norm_num))) (by positivity)
      · exact mul_le_mul_of_nonneg_left (correction_lower (by positivity) hq) (by positivity)
    _ = _ := by
      rw [mixture_eval hz]
      unfold corrected correction
      field_simp
      ring

theorem mixture_bound {z : ℝ} (hz : 0 < z) (hz' : z ≤ 3/2) :
    z^3 * D z ≤ mixture (z^4) := by
  rcases le_total z (1/2) with h | h
  · exact small_bound hz h
  · exact large_bound h hz'

end Stacks.Scalar


