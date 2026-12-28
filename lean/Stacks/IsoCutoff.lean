-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core

@[expose] public section

noncomputable section

open Drum MeasureTheory Set Real Filter Topology
open scoped ENNReal ContDiff

namespace Stacks.Iso

/-! Smooth approximations to the strict superlevel sets of the modulus.
The derivative in the value variable has unit mass as a function of the
translated level, before restricting the level to positive values. -/

def step (n : ℕ) (s : ℝ) : ℝ := smoothTransition (((n : ℝ) + 1) * s)

theorem step_smooth (n : ℕ) : ContDiff ℝ (1 : WithTop ℕ∞) (step n) :=
  smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)

theorem step_zero (n : ℕ) {s : ℝ} (hs : s ≤ 0) : step n s = 0 :=
  smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) hs)

theorem step_one (n : ℕ) {s : ℝ} (hs : 1 ≤ s) : step n s = 1 :=
  smoothTransition.one_of_one_le (one_le_mul_of_one_le_of_one_le (by simp) hs)

theorem step_eventually_one {s : ℝ} (hs : 0 < s) :
    ∀ᶠ n : ℕ in atTop, step n s = 1 := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1 / s))]
    with n hn
  exact smoothTransition.one_of_one_le ((div_le_iff₀ hs).mp (hn.trans (by simp)))

theorem step_mono (n : ℕ) : Monotone (step n) := fun _ _ h =>
  smoothTransition.monotone (mul_le_mul_of_nonneg_left h (by positivity))

theorem step_deriv_nonneg (n : ℕ) (s : ℝ) : 0 ≤ deriv (step n) s :=
  (step_mono n).deriv_nonneg

theorem step_deriv_zero (n : ℕ) {s : ℝ} (hs : s ≤ 0) : deriv (step n) s = 0 := by
  have h : IsLocalMin (step n) s :=
    Eventually.of_forall fun _ => (step_zero n hs).le.trans (smoothTransition.nonneg _)
  exact h.deriv_eq_zero

theorem step_deriv_at_one (n : ℕ) {s : ℝ} (hs : step n s = 1) : deriv (step n) s = 0 := by
  have h : IsLocalMax (step n) s :=
    Eventually.of_forall fun _ => (smoothTransition.le_one _).trans hs.ge
  exact h.deriv_eq_zero

theorem step_deriv_integrable (n : ℕ) : Integrable (deriv (step n)) := by
  have hc : HasCompactSupport (deriv (step n)) := by
    apply HasCompactSupport.intro (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    intro s hs
    rcases lt_or_ge s 0 with h | h
    · exact step_deriv_zero n h.le
    exact step_deriv_at_one n (step_one n (le_of_not_ge fun h' => hs ⟨h, h'⟩))
  exact ((step_smooth n).continuous_deriv le_rfl).integrable_of_hasCompactSupport hc

theorem integral_step_deriv (n : ℕ) : (∫ s, deriv (step n) s) = 1 := by
  have hb : Tendsto (step n) atBot (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_le_atBot (0 : ℝ)] with s hs using (step_zero n hs).symm
  have ht : Tendsto (step n) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs using (step_one n hs).symm
  rw [integral_of_hasDerivAt_of_tendsto
      (fun s => ((step_smooth n).differentiable one_ne_zero s).hasDerivAt)
      (step_deriv_integrable n) hb ht, sub_zero]

theorem step_deriv_integral (n : ℕ) :
    (∫⁻ s, ENNReal.ofReal (deriv (step n) s)) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal (step_deriv_integrable n)
    (ae_of_all _ (step_deriv_nonneg n)), integral_step_deriv, ENNReal.ofReal_one]

/-- For a positive level at most one of the two summands contributes.
Writing the cutoff this way avoids differentiating the modulus at zero. -/
def cutoff (n : ℕ) (t s : ℝ) : ℝ := step n (s - t) + step n (-s - t)

theorem cutoff_smooth (n : ℕ) (t : ℝ) : ContDiff ℝ (1 : WithTop ℕ∞) (cutoff n t) :=
  ((step_smooth n).comp (contDiff_id.sub contDiff_const)).add
    ((step_smooth n).comp (contDiff_id.neg.sub contDiff_const))

theorem cutoff_eq (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (s : ℝ) :
    cutoff n t s = step n (|s| - t) := by
  unfold cutoff
  rcases le_total 0 s with h | h
  · rw [abs_of_nonneg h, step_zero n (show -s - t ≤ 0 by linarith), add_zero]
  · rw [abs_of_nonpos h, step_zero n (show s - t ≤ 0 by linarith), zero_add]

theorem cutoff_deriv (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (s : ℝ) :
    |deriv (cutoff n t) s| = deriv (step n) (|s| - t) := by
  have hd := (step_smooth n).differentiable one_ne_zero
  have h₁ := (hd (s - t)).hasDerivAt.comp s ((hasDerivAt_id' s).sub_const t)
  have h₂ := (hd (-s - t)).hasDerivAt.comp s ((hasDerivAt_id' s).neg.sub_const t)
  have he : deriv (cutoff n t) s = deriv (step n) (s - t) - deriv (step n) (-s - t) := by
    simpa only [Function.comp_def, Pi.neg_apply, mul_one, mul_neg, sub_eq_add_neg]
      using! (h₁.add h₂).deriv
  rw [he]
  rcases le_total 0 s with h | h
  · rw [abs_of_nonneg h, step_deriv_zero n (show -s - t ≤ 0 by linarith), sub_zero,
      abs_of_nonneg (step_deriv_nonneg _ _)]
  · rw [abs_of_nonpos h, step_deriv_zero n (show s - t ≤ 0 by linarith), zero_sub,
      abs_neg, abs_of_nonneg (step_deriv_nonneg _ _)]

theorem grad_comp {d : ℕ} {f : Euc d → ℝ} (hf : Differentiable ℝ f)
    {u : ℝ → ℝ} (hu : Differentiable ℝ u) (x : Euc d) :
    √(gradSq (u ∘ f) x) = |deriv u (f x)| * √(gradSq f x) := by
  have he := ((hu (f x)).hasDerivAt.comp_hasFDerivAt x (hf x).hasFDerivAt).fderiv
  have hp (i : Fin d) : pd i (u ∘ f) x = deriv u (f x) * pd i f x := by
    unfold pd
    rw [he]
    rfl
  simp only [gradSq, hp, mul_pow, ← Finset.mul_sum, sqrt_mul (sq_nonneg _), sqrt_sq_eq_abs]

end Stacks.Iso
