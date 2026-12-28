-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.Core
public import Drum.Analysis

@[expose] public noncomputable section

open Drum Real MeasureTheory Set Filter Topology

namespace Stacks.FreeWave

/-- Fourier multiplier of the average of the two translations along each axis. -/
def step {d : ℕ} (h : ℝ) (ξ : Euc d) :=
  (∑ i : Fin d, Real.cos (2 * Real.pi * h * ξ i)) / d

theorem bounded {d : ℕ} (hd : 1 ≤ d) (h : ℝ) (ξ : Euc d) : |step h ξ| ≤ 1 := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d from hd)
  rw [step, abs_div, abs_of_pos hd', div_le_iff₀ hd', one_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => Real.abs_cos_le_one (2 * Real.pi * h * ξ i))

-- The same identity applies to each coordinate and to the angle of the average.
private theorem scaled_cos (m x : ℝ) :
    (m * x) ^ 2 * sinc (x / 2) ^ 2 = m ^ 2 * (2 * (1 - cos x)) := by
  have hs : x / 2 * sinc (x / 2) = sin (x / 2) := by
    by_cases hx : x / 2 = 0
    · rw [hx, zero_mul, sin_zero]
    · simp [sinc, hx, mul_div_cancel₀ _ hx]
  rw [← mul_pow, show m * x * sinc (x / 2) = (2 * m) * (x / 2 * sinc (x / 2)) by ring,
    hs, mul_pow, sin_sq_eq_half_sub, show 2 * (x / 2) = x by ring]
  ring

private theorem sinc_half_limit {x : ℕ → ℝ} (hx : Tendsto x atTop (𝓝 0)) :
    Tendsto (fun m => sinc (x m / 2)) atTop (𝓝 1) := by
  simpa only [Function.comp_def, zero_div, sinc_zero] using
    (continuous_sinc.tendsto _).comp (hx.div_const 2)

private theorem coordinate_limit (a : ℝ) :
    Tendsto (fun m : ℕ => (m : ℝ) ^ 2 * (2 * (1 - cos (a / m)))) atTop (𝓝 (a ^ 2)) := by
  have ha : Tendsto (fun m : ℕ => a / (m : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h := ((sinc_half_limit ha).pow 2).const_mul (a ^ 2)
  rw [one_pow, mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm' : (m : ℝ) ≠ 0 := by positivity
  rw [← scaled_cos, mul_div_cancel₀ _ hm']

private theorem scaled_step_limit {d : ℕ} (hd : 1 ≤ d) (t : ℝ) (ξ : Euc d) :
    Tendsto (fun m : ℕ => (m : ℝ) ^ 2 * (2 * (1 - step (√d * t / m) ξ)))
      atTop (𝓝 ((2 * π * t * ‖ξ‖) ^ 2)) := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d from hd)
  let a (i : Fin d) := 2 * π * t * √d * ξ i
  have h := (tendsto_finsetSum Finset.univ fun i _ => coordinate_limit (a i)).div_const (d : ℝ)
  have hnorm : (∑ i, a i ^ 2) / d = (2 * π * t * ‖ξ‖) ^ 2 := by
    simp only [a, mul_pow, Real.sq_sqrt hd'.le, ← Finset.mul_sum,
      ← EuclideanSpace.real_norm_sq_eq]
    field_simp
  rw [hnorm] at h
  refine h.congr' (Eventually.of_forall fun m => ?_)
  have harg (i : Fin d) : a i / m = 2 * π * (√d * t / m) * ξ i := by
    dsimp [a]
    ring
  simp only [harg, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, step]
  field_simp

/-- Chebyshev iterates of the averaged translations converge pointwise in frequency
to the free wave cosine multiplier. -/
theorem cheb_limit {d : ℕ} (hd : 1 ≤ d) (t : ℝ) (ξ : Euc d) :
    Tendsto (fun m : ℕ => Real.cos (m * Real.arccos (step (Real.sqrt d * t / m) ξ)))
      atTop (𝓝 (Real.cos (2 * Real.pi * t * ‖ξ‖))) := by
  let θ (m : ℕ) := arccos (step (√d * t / m) ξ)
  have hθ : Tendsto θ atTop (𝓝 0) := by
    have hd' : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d from hd)
    have hc : Continuous (fun h : ℝ => arccos (step h ξ)) := by
      unfold step
      fun_prop
    have hh : Tendsto (fun m : ℕ => √d * t / (m : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hzero : step 0 ξ = 1 := by simp [step, hd'.ne']
    simpa only [Function.comp_def, θ, hzero, arccos_one] using (hc.tendsto 0).comp hh
  -- Dividing by sinc squared also works when the angle vanishes.
  have hs := sinc_half_limit hθ
  have hsq : Tendsto (fun m : ℕ => ((m : ℝ) * θ m) ^ 2) atTop
      (𝓝 ((2 * π * t * ‖ξ‖) ^ 2)) := by
    have h := (scaled_step_limit hd t ξ).div (hs.pow 2) (by norm_num)
    rw [one_pow, div_one] at h
    refine h.congr' ?_
    filter_upwards [hs.eventually_ne one_ne_zero] with m hm
    have hb := abs_le.mp (bounded hd (√d * t / m) ξ)
    have hc : cos (θ m) = step (√d * t / m) ξ := cos_arccos hb.1 hb.2
    simp only [Pi.div_apply]
    rw [← hc, ← scaled_cos, mul_div_cancel_right₀ _ (pow_ne_zero 2 hm)]
  -- Cosine is even, so the square root gives the desired limit for either sign of t.
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.cos_abs, θ] using
    (Real.continuous_cos.tendsto _).comp hsq.sqrt

end Stacks.FreeWave
