-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.MomentTwo
public import Stacks.MomentConstants

@[expose] public section
noncomputable section

open Drum Real
namespace Stacks.Moment

variable (A : Domain) {q : ℕ}

def ratioA (q : ℕ) : ℝ :=
  Real.Gamma (1 + d A q / 2) / Real.Gamma (d A q / 2 + 1/2)

def ratioB (q : ℕ) : ℝ :=
  Real.Gamma (1 + d A q / 2) / Real.Gamma (d A q / 2 + 3/2)

theorem ratios (q : ℕ) :
    ratioA A q ^ 2 ≤ d A q / 2 + 1/2 ∧
    ratioB A q ^ 2 * (d A q / 2) ≤ 1 ∧
    ratioA A q * ratioB A q ≤ 1 :=
  Stacks.Gamma.gamma_ratios _ (half_pos (dim_pos A q))

theorem a_nonneg (hq : 2 ≤ q) : 0 ≤ a A q :=
  mul_nonneg (mul_nonneg (factor_pos A hq).le mMinus_pos.le)
    (mul_nonneg (chord_pos q (le_refl (1/2))).le
      (div_nonneg (M_nonneg A q _) (R_nonneg A hq)))

theorem b_nonneg (hq : 2 ≤ q) : 0 ≤ b A q :=
  mul_nonneg (mul_nonneg (inv_nonneg.mpr (factor_pos A hq).le) mPlus_pos.le)
    (mul_nonneg (chord_pos q (show (-1/2 : ℝ) ≤ 1/2 by norm_num)).le
      (div_nonneg (M_nonneg A q _) (R_nonneg A hq)))

theorem a_upper (hq : 3 ≤ q) :
    a A q ≤ factor A q * mMinus * (√π / 2 * ratioA A q) := by
  have hq' : 2 ≤ q := by omega
  have hp : 2 ≤ q - 1 := by omega
  have hcast : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have ht : 1 - A.fraction ((((q - 1 : ℕ) : ℝ) + A.dim) / 12) ≤ R A q := by
    rw [hcast, show (q : ℝ) - 1 + A.dim = d A q - 1 by unfold d; ring]
    exact resolvent_shift A hq'
  have hm := shifted_moment A hq' hp (le_refl (1/2)) (by rw [hcast]; ring) ht
  rw [gamma_three_halves, show 1 + d A q / 2 - 1/2 = d A q / 2 + 1/2 by ring] at hm
  exact mul_le_mul_of_nonneg_left hm (mul_nonneg (factor_pos A hq').le mMinus_pos.le)

theorem b_upper (hq : 2 ≤ q) :
    b A q ≤ (factor A q)⁻¹ * mPlus * (3 * √π / 4 * ratioB A q) := by
  have ht : 1 - A.fraction ((((q + 1 : ℕ) : ℝ) + A.dim) / 12) ≤ R A q := by
    refine le_trans (sub_le_sub_left (fraction_mono A ?_ ?_) 1) (one_sub_x_le A hq)
    · have := dim_pos A q
      positivity
    · unfold d
      push_cast
      linarith
  have hm := shifted_moment A hq (show 2 ≤ q + 1 by omega)
    (show (-1/2 : ℝ) ≤ 1/2 by norm_num) (by push_cast; ring) ht
  rw [gamma_five_halves, show 1 + d A q / 2 - -1/2 = d A q / 2 + 3/2 by ring] at hm
  exact mul_le_mul_of_nonneg_left hm
    (mul_nonneg (inv_nonneg.mpr (factor_pos A hq).le) mPlus_pos.le)

theorem factor_sq (hq : 2 ≤ q) :
    factor A q ^ 2 = ((q : ℝ) - 1) / (q * (d A q / 12)) := by
  have h : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hs : 0 < (q : ℝ) - 1 := by linarith
  have := dim_pos A q
  exact Real.sq_sqrt (by positivity)

theorem factor_two_sq : factor A 2 ^ 2 = 6 / d A 2 := by
  rw [factor_sq A (le_refl 2)]
  push_cast
  ring

theorem factor_ratio_sq (hq : 2 ≤ q) :
    factor A q ^ 2 * ratioA A q ^ 2 ≤ 6 := by
  refine (mul_le_mul_of_nonneg_left (ratios A q).1 (sq_nonneg (factor A q))).trans ?_
  have h : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq' : 0 < (q : ℝ) := by linarith
  have := dim_pos A q
  rw [factor_sq A hq]
  field_simp
  linarith [dim_ge A q]

theorem a_sq_ge_three (hq : 3 ≤ q) : a A q ^ 2 < 691 := by
  have hq' : 2 ≤ q := by omega
  calc
    _ ≤ (factor A q * mMinus * (√π / 2 * ratioA A q)) ^ 2 :=
      pow_le_pow_left₀ (a_nonneg A hq') (a_upper A hq) _
    _ = (factor A q ^ 2 * ratioA A q ^ 2) * (π / 4 * mMinus ^ 2) := by
      simp only [mul_pow, div_pow, Real.sq_sqrt Real.pi_pos.le]
      ring
    _ ≤ 6 * (π / 4 * mMinus ^ 2) :=
      mul_le_mul_of_nonneg_right (factor_ratio_sq A hq') (by positivity)
    _ = 3 * π / 2 * mMinus ^ 2 := by ring
    _ < _ := constant_691

theorem ab_ge_three (hq : 3 ≤ q) : a A q * b A q < 52 := by
  have hq' : 2 ≤ q := by omega
  have hf := factor_pos A hq'
  have ha := a_upper A hq
  calc
    _ ≤ (factor A q * mMinus * (√π / 2 * ratioA A q)) *
        ((factor A q)⁻¹ * mPlus * (3 * √π / 4 * ratioB A q)) :=
      mul_le_mul ha (b_upper A hq') (b_nonneg A hq') ((a_nonneg A hq').trans ha)
    _ = (3 * π / 8 * mMinus * mPlus) * (ratioA A q * ratioB A q) := by
      field_simp
      ring_nf
      rw [Real.sq_sqrt Real.pi_pos.le]
      ring
    _ ≤ 3 * π / 8 * mMinus * mPlus :=
      mul_le_of_le_one_right (mul_nonneg (mul_nonneg (by positivity) mMinus_pos.le)
        mPlus_pos.le) (ratios A q).2.2
    _ < _ := constant_52

theorem a_upper_two :
    a A 2 ≤ factor A 2 * mMinus * (√(d A 2) / 2 * √(Real.exp 1)) := by
  rw [a, chord_two, one_mul]
  exact mul_le_mul_of_nonneg_left (M_half_two A)
    (mul_nonneg (factor_pos A (le_refl 2)).le mMinus_pos.le)

theorem a_sq_two : a A 2 ^ 2 < 610 := by
  have hd := dim_pos A 2
  calc
    _ ≤ (factor A 2 * mMinus * (√(d A 2) / 2 * √(Real.exp 1))) ^ 2 :=
      pow_le_pow_left₀ (a_nonneg A (le_refl 2)) (a_upper_two A) _
    _ = 3 * Real.exp 1 / 2 * mMinus ^ 2 := by
      simp only [mul_pow, div_pow, factor_two_sq A, Real.sq_sqrt hd.le,
        Real.sq_sqrt (Real.exp_pos _).le]
      field_simp
      ring
    _ < _ := constant_610

theorem b_sq_two : b A 2 ^ 2 < 8 := by
  calc
    _ ≤ ((factor A 2)⁻¹ * mPlus * (3 * √π / 4 * ratioB A 2)) ^ 2 :=
      pow_le_pow_left₀ (b_nonneg A (le_refl 2)) (b_upper A (le_refl 2)) _
    _ = (3 * π / 16 * mPlus ^ 2) * (ratioB A 2 ^ 2 * (d A 2 / 2)) := by
      simp only [mul_pow, div_pow, inv_pow, factor_two_sq A, Real.sq_sqrt Real.pi_pos.le,
        inv_div]
      ring
    _ ≤ 3 * π / 16 * mPlus ^ 2 :=
      mul_le_of_le_one_right (by positivity) (ratios A 2).2.1
    _ < _ := constant_b_two

theorem ab_two : a A 2 * b A 2 < 74 := by
  have h : (a A 2 * b A 2)^2 ≤ 610 * 8 := by
    rw [mul_pow]
    exact mul_le_mul (a_sq_two A).le (b_sq_two A).le (sq_nonneg _) (by norm_num)
  nlinarith

end Stacks.Moment
end
