-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.EvenConjugation

@[expose] public section

noncomputable section

namespace Stacks.Even

open MeasureTheory Set Filter Polynomial
open scoped Topology Real ContDiff

/-! ### The even spectral kernel on tests -/

def sine (k u : ℝ) := Real.sin (k * u)
def cosine (k u : ℝ) := Real.cos (k * u)
def decay (t u : ℝ) := Real.exp (-t * u)

/-- The two frequency integrals of the distribution, taking the test transform first. -/
def spectrum (n : ℕ) (φ : ℝ → ℝ) : ℝ :=
  (∫ k in Ioi (0 : ℝ), k * (1 + k ^ 2) ^ n * action (cosine k) φ) +
  (∫ t in Ioc (0 : ℝ) 1, t * (1 - t ^ 2) ^ n * action (decay t) φ)

variable {R : ℝ} {φ u v : ℝ → ℝ}

theorem Test.kernelOp_test (h : Test R φ) (n : ℕ) : Test R (kernelOp n φ) := by
  induction n with
  | zero => exact h.deriv_test
  | succ n ih =>
    rw [kernelOp]
    simpa [Pi.sub_def] using ih.deriv_test.deriv_test.sub_mul ih 1

theorem action_by_parts (hφ : Test R φ) (hu : ∀ x, HasDerivAt u (v x) x) (hv : Continuous v) :
    action u (deriv φ) = -action v φ := by
  have hc : Continuous u := continuous_iff_continuousAt.mpr fun x => (hu x).continuousAt
  have he := integral_mul_deriv_eq_deriv_mul_of_integrable (u := φ) (v := u)
    (u' := deriv φ) (v' := v)
    (fun x _ => ((contDiff_infty_iff_deriv.mp hφ.1).1 x).hasDerivAt)
    (fun x _ => hu x) (hφ.integrable hv.locallyIntegrable)
    (hφ.deriv_test.integrable hc.locallyIntegrable) (hφ.integrable hc.locallyIntegrable)
  unfold action
  linarith

theorem action_const_mul (c : ℝ) (u φ : ℝ → ℝ) :
    action (fun x => c * u x) φ = c * action u φ := by
  simp only [action, mul_left_comm _ c, integral_const_mul]

theorem action_kernelOp (hφ : Test R φ) {a : ℝ}
    (hu : ∀ x, HasDerivAt u (v x) x) (hv : ∀ x, HasDerivAt v (a * u x) x) (n : ℕ) :
    action u (kernelOp n φ) = (a - 1) ^ n * (-action v φ) := by
  have hc : Continuous u := continuous_iff_continuousAt.mpr fun x => (hu x).continuousAt
  have hc' : Continuous v := continuous_iff_continuousAt.mpr fun x => (hv x).continuousAt
  induction n with
  | zero => simpa [kernelOp] using action_by_parts hφ hu hc'
  | succ n ih =>
    have ht := hφ.kernelOp_test n
    have he : action u (kernelOp (n+1) φ) =
        action u (deriv (deriv (kernelOp n φ))) - action u (kernelOp n φ) := by
      simp only [action, kernelOp, Pi.sub_apply, sub_mul]
      exact integral_sub (ht.deriv_test.deriv_test.integrable hc.locallyIntegrable)
        (ht.integrable hc.locallyIntegrable)
    rw [he, action_by_parts ht.deriv_test hu hc',
      action_by_parts ht (v := fun x => a * u x) hv (continuous_const.mul hc),
      action_const_mul, ih, pow_succ]
    ring

theorem sine_deriv (k x : ℝ) : HasDerivAt (sine k) (k * cosine k x) x := by
  convert ((hasDerivAt_id' x).const_mul k).sin using 1 <;> try rfl
  simp [cosine, mul_comm]

theorem sine_deriv_second (k x : ℝ) :
    HasDerivAt (fun x => k * cosine k x) (-(k ^ 2) * sine k x) x := by
  convert (((hasDerivAt_id' x).const_mul k).cos.const_mul k) using 1 <;> try rfl
  simp [sine]
  ring

theorem sine_kernelOp (hφ : Test R φ) (k : ℝ) (n : ℕ) :
    action (sine k) (kernelOp n φ) =
      (-1 : ℝ) ^ (n + 1) * (k * (1 + k ^ 2) ^ n * action (cosine k) φ) := by
  have h₁ := sine_deriv k
  have h₂ := sine_deriv_second k
  rw [action_kernelOp hφ (v := fun x => k * cosine k x) h₁ h₂, action_const_mul,
    show -(k ^ 2) - 1 = (-1 : ℝ) * (1 + k ^ 2) by ring, mul_pow, pow_succ]
  ring

theorem decay_kernelOp (hφ : Test R φ) (t : ℝ) (n : ℕ) :
    action (decay t) (kernelOp n φ) =
      (-1 : ℝ) ^ n * (t * (1 - t ^ 2) ^ n * action (decay t) φ) := by
  have h₁ (x : ℝ) : HasDerivAt (decay t) (-t * decay t x) x := by
    convert ((hasDerivAt_id' x).const_mul (-t)).exp using 1 <;> try rfl
    simp [decay, mul_comm]
  have h₂ (x : ℝ) : HasDerivAt (fun x => -t * decay t x) (t ^ 2 * decay t x) x := by
    convert (h₁ x).const_mul (-t) using 1
    ring
  rw [action_kernelOp hφ (v := fun x => -t * decay t x) h₁ h₂, action_const_mul,
    show t ^ 2 - 1 = (-1 : ℝ) * (1 - t ^ 2) by ring, mul_pow]
  ring

theorem sine_action_bound (hφ : Test R φ) (k : ℝ) :
    ‖action (sine k) φ‖ ≤ ∫ x, ‖φ x‖ := by
  apply norm_integral_le_of_norm_le (hφ.1.continuous.integrable_of_hasCompactSupport hφ.compact).norm
  refine .of_forall fun x => ?_
  rw [norm_mul, Real.norm_eq_abs (sine k x)]
  exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_sin_le_one _)

/-- Two integrations by parts give the integrable majorant 1/(1+k²). -/
theorem sine_action_integrable (hφ : Test R φ) :
    Integrable (fun k => action (sine k) φ) := by
  let ψ := deriv (deriv φ) - φ
  have hψ : Test R ψ := by simpa [ψ, Pi.sub_def] using hφ.deriv_test.deriv_test.sub_mul hφ 1
  have hm : StronglyMeasurable (fun k => action (sine k) φ) := by
    have hc : Continuous (fun p : ℝ × ℝ => φ p.2 * sine p.1 p.2) :=
      (hφ.1.continuous.comp continuous_snd).mul (by unfold sine; fun_prop)
    exact hc.stronglyMeasurable.integral_prod_right'
  apply (integrable_inv_one_add_sq.mul_const (∫ x, ‖ψ x‖)).mono' hm.aestronglyMeasurable
  refine .of_forall fun k => ?_
  have h₁ := sine_deriv k
  have h₂ := sine_deriv_second k
  have hs : Continuous (sine k) := by unfold sine; fun_prop
  have hc : Continuous (fun x => k * cosine k x) := by unfold cosine; fun_prop
  have he : action (sine k) ψ = -(1 + k ^ 2) * action (sine k) φ := by
    have he' : action (sine k) ψ =
        action (sine k) (deriv (deriv φ)) - action (sine k) φ := by
      simp only [action, ψ, Pi.sub_apply, sub_mul]
      exact integral_sub (hφ.deriv_test.deriv_test.integrable hs.locallyIntegrable)
        (hφ.integrable hs.locallyIntegrable)
    rw [he', action_by_parts hφ.deriv_test (v := fun x => k * cosine k x) h₁ hc,
      action_by_parts hφ (v := fun x => -(k ^ 2) * sine k x) h₂ (continuous_const.mul hs),
      action_const_mul]
    ring
  have hb := sine_action_bound hψ k
  rw [he, norm_mul, norm_neg, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 + k ^ 2)] at hb
  exact (le_inv_mul_iff₀ (by positivity : 0 < 1 + k ^ 2)).mpr hb

end Stacks.Even
end
