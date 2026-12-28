-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.MomentShift

@[expose] public section
noncomputable section

open Drum Real
namespace Stacks.Moment

variable (A : Domain)

theorem sqrt_tangent {t D : ℝ} (ht : 0 ≤ t) (hD : 0 < D) :
    √t ≤ √D / 2 * (t + 1 / D) := by
  apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr hD)
  have he : √D * (√D / 2 * (t + 1 / D)) = (D * t + 1) / 2 := by
    rw [← mul_assoc, ← mul_div_assoc, Real.mul_self_sqrt hD.le]
    field_simp
  rw [he]
  have hs := sq_nonneg (√D * √t - 1)
  rw [sub_sq, mul_pow, Real.sq_sqrt hD.le, Real.sq_sqrt ht] at hs
  linarith

/-- Include all modes at the raised energy. The additional summands are
nonnegative, even when there are no active modes at unit frequency. -/
theorem sum_sqrt_le {D : ℝ} (hD : 0 < D) :
    ∑ i ∈ A.active 1, √(A.leftOver 1 i) ≤
      √D / 2 * ∑ i ∈ A.active (1 + 1 / D), A.leftOver (1 + 1 / D) i := by
  have hi : A.active 1 ⊆ A.active (1 + 1 / D) := by
    intro i h
    rw [A.mem_active] at h ⊢
    exact h.trans (lt_add_of_pos_right _ (by positivity))
  calc
    _ ≤ ∑ i ∈ A.active 1, √D / 2 * A.leftOver (1 + 1 / D) i := by
      refine Finset.sum_le_sum fun i h => ?_
      rw [show A.leftOver (1 + 1 / D) i = A.leftOver 1 i + 1 / D by
        unfold Domain.leftOver; ring]
      exact sqrt_tangent (A.leftOver_bounds h).1.le hD
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg hi fun i h _ => (A.leftOver_bounds h).1.le)
        (by positivity)

theorem raised_power (n : ℕ) (hn : 0 < (n : ℝ)) :
    (√(1 + 1 / (n : ℝ))) ^ n ≤ √(Real.exp 1) := by
  rw [Real.le_sqrt (by positivity) (Real.exp_pos _).le, pow_right_comm,
    Real.sq_sqrt (by positivity)]
  calc
    _ ≤ (Real.exp (1 / (n : ℝ))) ^ n := by
      apply pow_le_pow_left₀ (by positivity) _ n
      linarith [Real.add_one_le_exp (1 / (n : ℝ))]
    _ = _ := by rw [← Real.exp_natCast_mul, mul_one_div_cancel hn.ne']

theorem raised_time {D : ℝ} (hD : 0 < D) :
    (D - 1) / 12 ≤ D / (12 * (1 + 1 / D)) := by
  field_simp
  nlinarith

/-- The order one comparison at squared frequency 1 + 1/d. -/
theorem raised_residual :
    coeff A 2 * (∑ i ∈ A.active (1 + 1 / d A 2), A.leftOver (1 + 1 / d A 2) i) ≤
      √(Real.exp 1) * R A 2 := by
  let D := d A 2
  have hD : 0 < D := dim_pos A 2
  have hE : 0 < 1 + 1 / D := by positivity
  have hm := A.residual_main (le_refl 2) (Real.sqrt_pos.mpr hE)
  rw [Real.sq_sqrt hE.le] at hm
  have hd : (↑(2 + A.dim) : ℝ) = D := by unfold D d; push_cast; ring
  have hk := raised_power (2 + A.dim) (by rw [hd]; exact hD)
  rw [hd] at hk
  have ht : 1 - A.fraction (D / (12 * (1 + 1 / D))) ≤ R A 2 := by
    refine le_trans (sub_le_sub_left (fraction_mono A ?_ (raised_time hD)) 1)
      (resolvent_shift A (le_refl 2))
    have : 2 ≤ D := dim_two A (le_refl 2)
    linarith
  have hp : (2 : ℕ) / (2 : ℝ) = 1 := by norm_num
  have he : ((2 : ℕ) : ℝ) + A.dim = D := by unfold D d; ring
  simp only [hp, Real.rpow_one, he] at hm
  refine le_trans (mul_le_mul_of_nonneg_left hm (coeff_pos A 2).le) ?_
  rw [mul_right_comm (weylConst 1 A.dim), ← mul_assoc,
    show weylConst 1 A.dim = weylConst ((2 : ℕ) / (2 : ℝ)) A.dim by rw [hp],
    coeff_loss, mul_comm _ ((√(1 + 1 / D)) ^ (2 + A.dim))]
  exact (mul_le_mul_of_nonneg_left ht (by positivity)).trans
    (mul_le_mul_of_nonneg_right hk (R_nonneg A (le_refl 2)))

/-- Exceptional half-order moment. -/
theorem M_half_two :
    M A 2 (1/2) / R A 2 ≤ √(d A 2) / 2 * √(Real.exp 1) := by
  apply (div_le_iff₀ (R_pos A (le_refl 2))).2
  have he : ((2 : ℕ) : ℝ) / 2 - 1/2 = 1/2 := by norm_num
  unfold M
  simp only [he, ← Real.sqrt_eq_rpow]
  refine le_trans (mul_le_mul_of_nonneg_left (sum_sqrt_le A (dim_pos A 2))
    (coeff_pos A 2).le) ?_
  rw [mul_left_comm, mul_assoc (√(d A 2) / 2)]
  exact mul_le_mul_of_nonneg_left (raised_residual A) (by positivity)

end Stacks.Moment
end
