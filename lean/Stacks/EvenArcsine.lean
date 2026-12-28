-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.EvenSign

@[expose] public section

noncomputable section

namespace Stacks.Even

open MeasureTheory Set Filter Polynomial
open scoped Topology Real ContDiff

/-! ### The arcsine weight and its polynomial corrections -/

/-- Lean's real square root vanishes at nonpositive arguments, so the weight is
automatically extended by zero at the endpoints and outside the interval. -/
def arcsine (R x : ℝ) : ℝ := 1 / Real.sqrt (R ^ 2 - x ^ 2)

variable {R x : ℝ}

theorem arcsine_pos (hx : x ∈ Ioo (-R) R) : 0 < arcsine R x := by
  have h : 0 < R ^ 2 - x ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hx.2) (sub_pos.mpr hx.1)]
  exact one_div_pos.mpr (Real.sqrt_pos.mpr h)

theorem arcsine_zero (hR : 0 < R) (hx : x ∉ Ioo (-R) R) : arcsine R x = 0 := by
  have h : R ^ 2 - x ^ 2 ≤ 0 := by
    simp only [mem_Ioo, not_and, not_lt] at hx
    rcases le_or_gt x (-R) with h | h
    · nlinarith
    · nlinarith [hx h]
  simp [arcsine, Real.sqrt_eq_zero_of_nonpos h]

theorem hasDerivAt_arcsin_div (hR : 0 < R) (hx : x ∈ Ioo (-R) R) :
    HasDerivAt (fun u => Real.arcsin (u / R)) (arcsine R x) x := by
  have hl : -1 < x / R := (lt_div_iff₀ hR).mpr (by simpa using hx.1)
  have hr : x / R < 1 := (div_lt_iff₀ hR).mpr (by simpa using hx.2)
  have he : 1 - (x / R) ^ 2 = (R ^ 2 - x ^ 2) / R ^ 2 := by
    rw [div_pow, sub_div, div_self (pow_ne_zero 2 hR.ne')]
  have hnn : 0 ≤ R ^ 2 - x ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hx.2) (sub_pos.mpr hx.1)]
  convert (Real.hasDerivAt_arcsin hl.ne' hr.ne).comp x
    ((hasDerivAt_id' x).div_const R) using 1
  · rfl
  rw [he, Real.sqrt_div hnn, Real.sqrt_sq hR.le, arcsine]
  field_simp

/-- Integrability follows from the continuous primitive even at the two singular ends. -/
theorem arcsine_integrable_Ioc (hR : 0 < R) : IntegrableOn (arcsine R) (Ioc (-R) R) :=
  intervalIntegral.integrableOn_deriv_of_nonneg
    (g := fun u => Real.arcsin (u / R)) (by fun_prop)
    (fun _ hx => hasDerivAt_arcsin_div hR hx) (fun _ hx => (arcsine_pos hx).le)

theorem arcsine_integrable (hR : 0 < R) : IntegrableOn (arcsine R) (Ioo (-R) R) :=
  (arcsine_integrable_Ioc hR).mono_set Ioo_subset_Ioc_self

theorem arcsine_mass (hR : 0 < R) : moment (-R) R (arcsine R) 0 = π := by
  have hle : -R ≤ R := by linarith
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mpr
    (arcsine_integrable_Ioc hR)
  simp only [moment, pow_zero, one_mul]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hle,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (f := fun u => Real.arcsin (u / R)) hle (by fun_prop)
      (fun _ hx => hasDerivAt_arcsin_div hR hx) hi,
    neg_div, div_self hR.ne', Real.arcsin_one, Real.arcsin_neg_one]
  ring

/-- Polynomial term in the Cauchy transform of the j-th weighted monomial. -/
def Q (R : ℝ) (j : ℕ) : ℝ[X] :=
  C (-(1 / π)) * ∑ i ∈ Finset.range j,
    X ^ (j - 1 - i) * C (moment (-R) R (arcsine R) i)

@[simp] theorem Q_zero (R : ℝ) : Q R 0 = 0 := by simp [Q]

theorem eval_Q (R : ℝ) (j : ℕ) (s : ℝ) :
    (Q R j).eval s = -(1 / π) * ∑ i ∈ Finset.range j,
      s ^ (j - 1 - i) * moment (-R) R (arcsine R) i := by
  simp only [Q, eval_mul, eval_C, eval_finsetSum, eval_pow, eval_X]

/-- Pairing against Q is triangular in the ordinary moments of b. -/
theorem neg_integral_Q {b : ℝ → ℝ} (hb : IntegrableOn b (Ioo (-R) R)) (j : ℕ) :
    -(∫ s in Ioo (-R) R, (Q R j).eval s * b s) =
      1 / π * ∑ i ∈ Finset.range j, moment (-R) R (arcsine R) i *
        moment (-R) R b (j - 1 - i) := by
  have e (s : ℝ) : (Q R j).eval s * b s = -(1 / π) *
      ∑ i ∈ Finset.range j, moment (-R) R (arcsine R) i * (s ^ (j - 1 - i) * b s) := by
    rw [eval_Q, mul_assoc, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [e]
  rw [integral_const_mul, neg_mul, neg_neg]
  rw [integral_finsetSum _ (fun i _ =>
    (integrable_moment hb (j - 1 - i)).const_mul (moment (-R) R (arcsine R) i))]
  simp only [moment, integral_const_mul]

/-- With all lower moments zero the top coefficient of the negative correction
is exactly one. This form also applies to the constant correction at j = 1. -/
theorem neg_integral_Q_succ (hR : 0 < R) {b : ℝ → ℝ} (hb : IntegrableOn b (Ioo (-R) R))
    {j : ℕ} (hz : ∀ i < j, moment (-R) R b i = 0) :
    -(∫ s in Ioo (-R) R, (Q R (j + 1)).eval s * b s) = moment (-R) R b j := by
  rw [neg_integral_Q hb, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos j))]
  · rw [arcsine_mass hR, Nat.add_sub_cancel, Nat.sub_zero, ← mul_assoc,
      one_div_mul_cancel Real.pi_ne_zero, one_mul]
  intro i hi hn
  have := Finset.mem_range.mp hi
  rw [hz _ (by omega), mul_zero]

/-- Explicit moment identity for the interior representative. The Hilbert transform
input is isolated here, independent of the sign and density arguments. -/
def MomentIdentity (R : ℝ) (h b : ℝ → ℝ) : Prop :=
  ∀ j : ℕ, moment (-R) R (fun x => h x * arcsine R x) j =
    -(∫ s in Ioo (-R) R, (Q R j).eval s * b s)

/-- The first n moments of b give n+1 orthogonality relations on h. -/
theorem MomentIdentity.initial {h b : ℝ → ℝ} (he : MomentIdentity R h b)
    (hb : IntegrableOn b (Ioo (-R) R)) {n : ℕ}
    (hz : ∀ i < n, moment (-R) R b i = 0) :
    ∀ j ≤ n, moment (-R) R (fun x => h x * arcsine R x) j = 0 := by
  intro j hj
  rw [he j, neg_integral_Q hb]
  suffices heq : (∑ i ∈ Finset.range j, moment (-R) R (arcsine R) i *
      moment (-R) R b (j - 1 - i)) = 0 by rw [heq, mul_zero]
  apply Finset.sum_eq_zero
  intro i hi
  have := Finset.mem_range.mp hi
  rw [hz _ (by omega), mul_zero]

/-- After h vanishes, the full triangular system successively recovers every
moment of b. -/
theorem MomentIdentity.all_moments {h b : ℝ → ℝ} (he : MomentIdentity R h b)
    (hR : 0 < R) (hb : IntegrableOn b (Ioo (-R) R))
    (hh : ∀ x ∈ Ioo (-R) R, h x = 0) (j : ℕ) :
    moment (-R) R b j = 0 := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rw [← neg_integral_Q_succ hR hb ih, ← he (j + 1)]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    simp [hh x hx]

/-- The even-dimensional moment argument, with the interior ODE solution and
the Hilbert transform moment identity as inputs. -/
theorem vanish_of_moment_identity (hR : 0 < R) {n : ℕ} {c : ℝ} {p : ℝ[X]}
    (hp : p.degree < n) {b : ℝ → ℝ} (hb : IntegrableOn b (Ioo (-R) R))
    (hz : ∀ i < n, moment (-R) R b i = 0) (he : MomentIdentity R (profile c p) b) :
    (∀ x ∈ Ioo (-R) R, profile c p x = 0) ∧
      ∀ᵐ x ∂volume.restrict (Ioo (-R) R), b x = 0 := by
  have hh := profile_eq_zero_of_moments hp (arcsine_integrable hR)
    (fun _ hx => arcsine_pos hx) (he.initial hb hz)
  exact ⟨hh, ae_eq_zero_of_moments hb (he.all_moments hR hb hh)⟩

end Stacks.Even
end
