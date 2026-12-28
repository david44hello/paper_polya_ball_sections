-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Stacks.ProfileCore
public import Stacks.ProfileAnalytic
@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal ComplexConjugate FourierTransform
namespace Stacks.Radial
open Stationary
variable {R : ℝ} {s m : ℕ} {F G : ℂ → ℂ}


variable {η : ℝ → ℝ}

/-- A line in complex frequency space with fixed real perpendicular
frequency of squared length a. -/
theorem root_bound {a : ℝ} (ha : 0 ≤ a) {z w : ℂ} (he : w^2 = 1 - (a+z^2)) :
    |w.re| ≤ 1 + |z.im| := by
  have hn : ‖w^2‖ ≤ 1 + (a + ‖z^2‖) := by
    rw [he]
    apply le_trans (norm_sub_le _ _)
    rw [norm_one]
    exact add_le_add_right (by
      simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha] using norm_add_le (a:ℂ) (z^2)) _
  have hn' (u : ℂ) : ‖u^2‖ = u.re^2 + u.im^2 := by
    rw [norm_pow,← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [hn',hn'] at hn
  have hr : w.re^2 - w.im^2 = 1 - (a + (z.re^2-z.im^2)) := by
    simpa [sq,Complex.mul_re] using congrArg Complex.re he
  nlinarith [sq_abs w.re,sq_abs z.im,abs_nonneg z.im]

def measure (η : ℝ → ℝ) (z : ℂ) := ‖variationF η z‖ + ‖variationG η z‖

theorem variation_bound (h : Even.Test R η) (hr : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 0 ≤ a → ∀ z : ℂ,
      measure η (a+z^2) ≤ C * Real.exp (R*|z.im|) := by
  have hi : Integrable η := h.1.continuous.integrable_of_hasCompactSupport h.compact
  have hs := h.2.trans Ioo_subset_Icc_self
  let M := ∫ r, |η r|
  have hm : 0 ≤ M := integral_nonneg fun _ => abs_nonneg _
  refine ⟨(R+1)*M*Real.exp R + 1,by positivity,fun a ha z => ?_⟩
  let w := (1 - ((a:ℂ)+z^2)) ^ ((2:ℕ)⁻¹:ℂ)
  have hw : w^2 = 1-((a:ℂ)+z^2) := Complex.cpow_nat_inv_pow _ two_ne_zero
  have hle := root_bound ha hw
  have he : Real.exp (R*|w.re|) ≤ Real.exp R * Real.exp (R*|z.im|) := by
    rw [← Real.exp_add,Real.exp_le_exp]
    nlinarith
  apply (add_le_add (norm_variationF_le_exp hr.le hs hi hw)
    (norm_variationG_le_exp hr.le hs hi hw)).trans
  calc
    _ = (R+1)*M * Real.exp (R*|w.re|) := by unfold M; ring
    _ ≤ (R+1)*M * (Real.exp R * Real.exp (R*|z.im|)) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ ≤ _ := by rw [← mul_assoc]; gcongr; linarith

theorem twice (h : Even.Test R η) (w : ℂ) :
    combinedProfile (variationF (deriv (deriv η))) (variationG (deriv (deriv η))) w =
    w^2 * combinedProfile (variationF η) (variationG η) w := by
  have hh := h.deriv_test.deriv_test
  rw [combinedProfile_variation hh.compact (hh.1.continuous.integrable_of_hasCompactSupport hh.compact),
    combinedProfile_variation h.compact (h.1.continuous.integrable_of_hasCompactSupport h.compact),
    Paley.profile_deriv h.deriv_test.1 h.deriv_test.compact,Paley.profile_deriv h.1 h.compact]
  ring

theorem recurrence (h : Even.Test R η) (z : ℂ) (hz : z ≠ 1) :
    measure (deriv (deriv η)) z = ‖1-z‖ * measure η z := by
  let w := (1-z)^((2:ℕ)⁻¹:ℂ)
  have hw : w^2 = 1-z := Complex.cpow_nat_inv_pow _ two_ne_zero
  have hw' : w ≠ 0 := fun hh => hz (by rw [hh] at hw; linear_combination hw)
  have h1 := twice h w
  have h2 := twice h (-w)
  simp only [combinedProfile,neg_sq,hw,sub_sub_cancel] at h1 h2
  have hf : variationF (deriv (deriv η)) z = (1-z)*variationF η z := by
    apply mul_left_cancel₀ (mul_ne_zero (two_ne_zero' ℂ) hw')
    linear_combination h1 - h2
  have hg : variationG (deriv (deriv η)) z = (1-z)*variationG η z := by
    apply mul_left_cancel₀ (two_ne_zero' ℂ)
    linear_combination h1 + h2
  rw [measure,measure,hf,hg,norm_mul,norm_mul,mul_add]

/-- Real-frequency decay of the two entire variation profiles to
arbitrary order, proved by integration by parts in the test. -/
theorem rapid (h : Even.Test R η) (hr : 0 < R) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 0 ≤ a → (1+a)^j * measure η a ≤ C := by
  induction j generalizing η with
  | zero =>
    obtain ⟨C,hc,hb⟩ := variation_bound h hr
    exact ⟨C,hc,fun a ha => by simpa using hb a ha 0⟩
  | succ j ih =>
    obtain ⟨C,hc,hb⟩ := ih h
    obtain ⟨D,hd,hb'⟩ := ih h.deriv_test.deriv_test
    refine ⟨2*C+D,by positivity,fun a ha => ?_⟩
    have hm : 0 ≤ measure η a := by unfold measure; positivity
    have he : (1+a) * measure η a ≤ 2 * measure η a + measure (deriv (deriv η)) a := by
      by_cases h1 : (a:ℂ) = 1
      · have he' : a = 1 := by exact_mod_cast h1
        subst a
        have ht : 0 ≤ measure (deriv (deriv η)) 1 := by unfold measure; positivity
        simp only [Complex.ofReal_one]
        linarith
      rw [recurrence h _ h1,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
        Real.norm_eq_abs]
      nlinarith [mul_le_mul_of_nonneg_right (neg_le_abs (1-a)) hm]
    rw [pow_succ,mul_assoc]
    linarith only [mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (1+a)^j),hb a ha,hb' a ha]

end Stacks.Radial
