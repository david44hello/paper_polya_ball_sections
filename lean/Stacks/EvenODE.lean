-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.EvenTests
public import Stacks.EvenSign

@[expose] public section

noncomputable section

namespace Stacks.Even

open MeasureTheory Set Filter Polynomial
open scoped Topology Real ContDiff

/-! ### Distributional solutions on the open interval -/

variable {R : ℝ} {φ h : ℝ → ℝ} {n : ℕ}

theorem exists_polynomial_primitive (p : ℝ[X]) : ∃ q : ℝ[X], q.derivative = p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨u, rfl⟩ := hp
    obtain ⟨v, rfl⟩ := hq
    exact ⟨u + v, by simp⟩
  | monomial n a =>
    refine ⟨monomial (n + 1) (a / (n + 1)), ?_⟩
    rw [derivative_monomial_succ, div_mul_cancel₀ _ (by positivity)]

theorem primitive_degree {p q : ℝ[X]} (hp : p.degree < n) (hq : q.derivative = -p)
    (d : ℝ) : (q + C d).degree < ↑(n + 1) := by
  have hn : q.natDegree ≤ n := by
    by_cases h0 : q.natDegree = 0
    · simp [h0]
    have he := degree_derivative h0
    rw [hq, degree_neg] at he
    rw [he] at hp
    have : q.natDegree - 1 < n := by exact_mod_cast hp
    omega
  apply lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
  · exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hn))
  · exact degree_C_le.trans_lt (by exact_mod_cast Nat.succ_pos n)

theorem profile_deriv {p q : ℝ[X]} (hq : q.derivative = -p) (c x : ℝ) :
    HasDerivAt (profile c q) (2 * profile c q x - profile c p x) x := by
  have hd := ((Real.hasDerivAt_exp x).const_mul c).add
    (((hasDerivAt_id' x).const_mul 2).exp.mul (q.hasDerivAt x))
  convert hd using 1 <;> try rfl
  simp only [profile, hq, eval_neg]
  ring

/-- One step of inversion of 2 − D on the smooth representatives. -/
theorem action_profile_adj {p q : ℝ[X]} (hq : q.derivative = -p) (c : ℝ)
    (hφ : Test R φ) : action (profile c q) (adj 2 φ) = action (profile c p) φ := by
  have hf := (continuous_profile c q).locallyIntegrable (μ := volume)
  have hg := (continuous_profile c p).locallyIntegrable (μ := volume)
  have hi := hφ.integrable hf
  have hj := hφ.integrable hg
  have hk := hφ.deriv_test.integrable hf
  have hd : Integrable (fun x => φ x * (2 * profile c q x - profile c p x)) := by
    apply ((hi.const_mul 2).sub hj).congr
    exact .of_forall fun x => by simp only [Pi.sub_apply]; ring
  have he := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := φ) (u' := deriv φ) (v := profile c q)
    (v' := fun x => 2 * profile c q x - profile c p x)
    (fun x _ => ((contDiff_infty_iff_deriv.mp hφ.1).1 x).hasDerivAt)
    (fun x _ => profile_deriv hq c x) hd hk hi
  have e₁ (x : ℝ) : φ x * (2 * profile c q x - profile c p x) =
      2 * (φ x * profile c q x) - φ x * profile c p x := by ring
  have e₂ (x : ℝ) : adj 2 φ x * profile c q x =
      deriv φ x * profile c q x + 2 * (φ x * profile c q x) := by unfold adj; ring
  simp only [e₁, integral_sub (hi.const_mul 2) hj] at he
  simp only [action, e₂, integral_add hk (hi.const_mul 2)]
  linarith

theorem action_profile_add_const (c d : ℝ) (p : ℝ[X]) (hφ : Test R φ) :
    action (profile c (p + C d)) φ =
      action (profile c p) φ + d * action (fun x => Real.exp (2 * x)) φ := by
  have hi := hφ.integrable (continuous_profile c p).locallyIntegrable
  have hj := hφ.integrable (u := fun x => Real.exp (2 * x))
    (Continuous.locallyIntegrable (by fun_prop))
  unfold action
  rw [← integral_const_mul, ← integral_add hi (hj.const_mul d)]
  apply integral_congr_ae
  exact .of_forall fun x => by simp [profile]; ring

/-- Solve the successive first-order equations on tests, without assuming that
the intermediate derivatives are given by functions. -/
theorem TestLinear.solve {T : (ℝ → ℝ) → ℝ} (hR : 0 < R) (hT : TestLinear R T)
    (he : ∀ φ, Test R φ → T ((adj 2)^[n] (adj 1 φ)) = 0) :
    ∃ (c : ℝ) (p : ℝ[X]), p.degree < n ∧ ∀ φ, Test R φ → T φ = action (profile c p) φ := by
  induction n generalizing T with
  | zero =>
    obtain ⟨c, hc⟩ := hT.first_order hR 1 he
    refine ⟨c, 0, by simp, fun φ hφ => ?_⟩
    rw [hc φ hφ, action, ← integral_const_mul, action]
    apply integral_congr_ae
    exact .of_forall fun x => by simp [profile]; ring
  | succ n ih =>
    have he' : ∀ φ, Test R φ → (T ∘ adj 2) ((adj 2)^[n] (adj 1 φ)) = 0 := by
      intro φ hφ
      simpa only [Function.iterate_succ_apply', Function.comp_apply] using he φ hφ
    obtain ⟨c, p, hp, hc⟩ := ih (hT.comp_adj 2) he'
    obtain ⟨q, hq⟩ := exists_polynomial_primitive (-p)
    have hS := hT.sub (testLinear_action (continuous_profile c q).locallyIntegrable R)
    have hz (φ : ℝ → ℝ) (hφ : Test R φ) : (T - action (profile c q)) (adj 2 φ) = 0 := by
      rw [Pi.sub_apply, action_profile_adj hq c hφ, sub_eq_zero]
      exact hc φ hφ
    obtain ⟨d, hd⟩ := hS.first_order hR 2 hz
    refine ⟨c, q + C d, primitive_degree hp hq d, fun φ hφ => ?_⟩
    rw [action_profile_add_const c d q hφ]
    have ht := hd φ hφ
    rw [Pi.sub_apply] at ht
    linarith

/-- Test interpretation of (D−1)(2−D)ⁿ h = 0 in the interior. The overall sign
of the adjoint is immaterial in the homogeneous equation. -/
def InteriorEquation (R : ℝ) (n : ℕ) (h : ℝ → ℝ) : Prop :=
  ∀ φ, Test R φ → (∫ x, (adj 2)^[n] (adj 1 φ) x * h x) = 0

/-- The differential equation determines a smooth interior representative of h. -/
theorem InteriorEquation.representative (he : InteriorEquation R n h)
    (hR : 0 < R) (hh : LocallyIntegrable h) :
    ∃ (c : ℝ) (p : ℝ[X]), p.degree < n ∧
      h =ᵐ[volume.restrict (Ioo (-R) R)] profile c p := by
  obtain ⟨c, p, hp, hc⟩ := (testLinear_action hh R).solve hR (n := n) he
  refine ⟨c, p, hp, ?_⟩
  have hg := (continuous_profile c p).locallyIntegrable (μ := volume)
  have hz : ∀ᵐ x, x ∈ Ioo (-R) R → (h - profile c p) x = 0 := by
    apply isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hh.sub hg).locallyIntegrableOn _)
    intro φ hφ _ hsub
    have ht : Test R φ := ⟨hφ, hsub⟩
    simp only [Pi.sub_apply, smul_eq_mul, mul_sub]
    rw [integral_sub (ht.integrable hh) (ht.integrable hg), sub_eq_zero]
    exact hc φ ht
  apply (ae_restrict_iff' measurableSet_Ioo).mpr
  filter_upwards [hz] with x hx hx'
  exact sub_eq_zero.mp (hx hx')

end Stacks.Even
end
