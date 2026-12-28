-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Arc
public import Stacks.EvenRegularization

@[expose] public section

noncomputable section

namespace Stacks.Even

open MeasureTheory Set Filter Polynomial
open scoped Topology Real ContDiff

/-! ### Agreement with the symmetric principal value -/

variable {R s ε : ℝ}

theorem arcsine_eq_weight (R : ℝ) : arcsine R = Arc.weight R := by
  ext x
  simp [arcsine, Arc.weight, Arc.semicircle]

theorem moment_eq_arc (hR : 0 < R) (j : ℕ) :
    moment (-R) R (arcsine R) j = Arc.moment R j := by
  rw [moment, arcsine_eq_weight, Arc.moment,
    intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]

theorem Q_eq_arc (hR : 0 < R) (j : ℕ) : Q R j = Arc.Q R j := by
  apply Polynomial.funext
  intro x
  simp only [eval_Q, Arc.eval_Q, moment_eq_arc hR]
  ring

theorem regularized_monomial_integral (hR : 0 < R) (hε : 0 < ε) (s : ℝ) (j : ℕ) :
    moment (-R) R (fun x => oddKernel ε (s - x) * arcsine R x) j =
      (weightedTransform R j (point s ε)).re := by
  have he := pairing_inner hR hε (fun _ => 1) j s
  rw [mul_one, ← neg_eq_iff_eq_neg] at he
  rw [← he, ← integral_neg]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x _
  dsimp only [pairingIntegrand, oddKernel]
  rw [show x - s = -(s - x) by ring, neg_sq]
  ring

/-- Regularisation by a smooth odd kernel and the symmetric principal value give
the same limit for every polynomial times the arcsine density. -/
theorem regularized_sub_truncated (hs : s ∈ Ioo (-R) R) (p : ℝ[X]) :
    Tendsto (fun ε =>
      regularized R (fun x => p.eval x * Arc.weight R x) ε s -
      Arc.truncatedIntegral R s ε (fun x => p.eval x * Arc.kernel R s x) / π)
      (𝓝[>] 0) (𝓝 0) := by
  have hR : 0 < R := by linarith [hs.1, hs.2]
  have ht : Tendsto (fun ε => ∑ j ∈ Finset.range (p.natDegree + 1),
      p.coeff j * (weightedTransform R j (point s ε)).re / π)
      (𝓝[>] 0) (𝓝 (∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j * (Arc.Q R j).eval s)) := by
    refine tendsto_finsetSum _ fun j _ => ?_
    have hh := ((weighted_re_tendsto hR hs j).const_mul (p.coeff j)).div_const π
    rw [Q_eq_arc hR, mul_left_comm, mul_div_cancel_left₀ _ Real.pi_ne_zero] at hh
    exact hh
  have he := ht.sub (Arc.hilbert_polynomial hs p)
  rw [sub_self] at he
  refine he.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hpos : 0 < ε := hε
  have hc : Continuous (fun x => oddKernel ε (s - x)) := by
    unfold oddKernel
    exact Continuous.div (by fun_prop) (by fun_prop) (fun _ => by positivity)
  have hi := integrable_mul_on_interval (arcsine_integrable hR) hc.continuousOn
  have hswap (x : ℝ) : oddKernel ε (s - x) * (p.eval x * Arc.weight R x) =
      p.eval x * (oddKernel ε (s - x) * arcsine R x) := by
    rw [arcsine_eq_weight, mul_left_comm]
  simp only [regularized, hswap, integral_eval_mul hi, regularized_monomial_integral hR hpos,
    ← Finset.sum_mul, div_eq_mul_inv, one_mul]
  ring

end Stacks.Even
end
