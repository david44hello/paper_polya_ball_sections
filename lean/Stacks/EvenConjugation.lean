-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.EvenODE
public import Stacks.EvenWeak

@[expose] public section

noncomputable section

namespace Stacks.Even

open MeasureTheory Set Filter Polynomial
open scoped Topology Real ContDiff

/-! ### Conjugation of the even differential operator -/

/-- The test operator D(D²−1)ⁿ, equal to the adjoint of D(1−D²)ⁿ up to an overall
sign. The equation in question is homogeneous. -/
def kernelOp : ℕ → (ℝ → ℝ) → (ℝ → ℝ)
  | 0, φ => deriv φ
  | n + 1, φ => deriv (deriv (kernelOp n φ)) - kernelOp n φ

def twist (φ : ℝ → ℝ) (x : ℝ) : ℝ := Real.exp x * φ x

variable {R : ℝ} {φ f b : ℝ → ℝ}

theorem Test.twist_test (hφ : Test R φ) : Test R (twist φ) :=
  ⟨(by fun_prop : ContDiff ℝ ∞ Real.exp).mul hφ.1, tsupport_mul_subset_right.trans hφ.2⟩

theorem Test.iterated (hφ : Test R φ) (n : ℕ) : Test R (iteratedDeriv n φ) := by
  induction n with
  | zero => simpa using hφ
  | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv_test

theorem Test.adj_iterate (hφ : Test R φ) (r : ℝ) (n : ℕ) : Test R ((adj r)^[n] φ) := by
  induction n with
  | zero => exact hφ
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.adj_test r

theorem deriv_twist (hφ : Test R φ) : deriv (twist φ) = twist (adj 1 φ) := by
  ext x
  have hd := ((contDiff_infty_iff_deriv.mp hφ.1).1 x).hasDerivAt
  unfold twist
  rw [((Real.hasDerivAt_exp x).fun_mul hd).deriv, adj]
  ring

theorem deriv_adj (hφ : Test R φ) (r : ℝ) : deriv (adj r φ) = adj r (deriv φ) := by
  ext x
  have hd := (contDiff_infty_iff_deriv.mp hφ.1).1 x
  have hd' := (contDiff_infty_iff_deriv.mp hφ.deriv_test.1).1 x
  unfold adj
  rw [deriv_fun_add hd' (hd.const_mul _), deriv_const_mul r hd]

theorem iterated_adj (hφ : Test R φ) (r : ℝ) (n : ℕ) :
    iteratedDeriv n (adj r φ) = adj r (iteratedDeriv n φ) := by
  induction n with
  | zero => simp
  | succ n ih => rw [iteratedDeriv_succ, ih, deriv_adj (hφ.iterated n), iteratedDeriv_succ]

theorem twist_second (hφ : Test R φ) :
    deriv (deriv (twist φ)) - twist φ = twist (deriv (adj 2 φ)) := by
  rw [deriv_twist hφ, deriv_twist (hφ.adj_test 1), deriv_adj hφ]
  ext x
  simp only [Pi.sub_apply, twist]
  rw [adj, deriv_adj hφ]
  simp only [adj]
  ring

/-- Conjugation replaces D by D+1 on tests and factors (D+1)²−1 as D(D+2). -/
theorem kernelOp_twist (hφ : Test R φ) (n : ℕ) :
    kernelOp n (twist φ) = twist (iteratedDeriv n ((adj 2)^[n] (adj 1 φ))) := by
  induction n with
  | zero => rw [kernelOp, iteratedDeriv_zero, deriv_twist hφ, Function.iterate_zero_apply]
  | succ n ih =>
    have ht := (hφ.adj_test 1).adj_iterate 2 n
    rw [kernelOp, ih, twist_second (ht.iterated n), Function.iterate_succ_apply',
      iteratedDeriv_succ, iterated_adj ht]

/-- Pull the exponential outside the convolution and move Dⁿ by testing against
a translate. This is a whole-line weak derivative calculation for each u. -/
theorem conjugate_pairing {n : ℕ} (hd : WeakDerivative n (conjugateInput f) b)
    (hφ : Test R φ) (u : ℝ) :
    Real.exp (-u) * (∫ r, kernelOp n (twist φ) (u + r) * f (-r)) =
      (-1 : ℝ) ^ n * ∫ r, (adj 2)^[n] (adj 1 φ) (u + r) * b r := by
  let ψ := (adj 2)^[n] (adj 1 φ)
  have hψ : Test R ψ := (hφ.adj_test 1).adj_iterate 2 n
  have hc : ContDiff ℝ ∞ (fun r => ψ (u + r)) := hψ.1.comp (contDiff_const.add contDiff_id)
  have hk : HasCompactSupport (fun r => ψ (u + r)) :=
    hψ.compact.comp_homeomorph (Homeomorph.addLeft u)
  have he := hd _ hc hk
  rw [iteratedDeriv_comp_const_add] at he
  change _ = (-1 : ℝ) ^ n * ∫ r, ψ (u + r) * b r
  rw [he, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul, ← integral_const_mul,
    kernelOp_twist hφ]
  apply integral_congr_ae
  refine .of_forall fun r => ?_
  simp only [twist, conjugateInput, ψ, Real.exp_add, Real.exp_neg]
  have := Real.exp_ne_zero u
  field_simp

end Stacks.Even
end
