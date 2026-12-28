-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.MomentBase

@[expose] public section
noncomputable section

open Drum Real
namespace Stacks.Moment

theorem mMinus_pos : 0 < mMinus := by
  unfold mMinus
  positivity

theorem mPlus_pos : 0 < mPlus := by
  unfold mPlus
  positivity

theorem mMinus_lt : mMinus < 12.1 := by
  have hh : √2 < (1.415 : ℝ) := by
    rw [Real.sqrt_lt (by norm_num) (by norm_num)]
    norm_num
  unfold mMinus
  linarith

theorem mPlus_lt : mPlus < 3.61 := by
  have hh : (1.414 : ℝ) < √2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  unfold mPlus
  field_simp
  linarith

theorem gamma_three_halves : Real.Gamma (2 - 1/2) = √π / 2 := by
  rw [show (2 - 1/2 : ℝ) = 1/2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq]
  ring

theorem gamma_five_halves : Real.Gamma (2 - -1/2) = 3 * √π / 4 := by
  rw [show (2 - -1/2 : ℝ) = (2 - 1/2) + 1 by norm_num,
    Real.Gamma_add_one (by norm_num), gamma_three_halves]
  ring

theorem chord_two : chord 2 (1/2) = 1 := by
  have hg : 0 < Real.Gamma (2 - 1/2) := Real.Gamma_pos_of_pos (by norm_num)
  unfold chord
  rw [show 1 + ((2 : ℕ) : ℝ) / 2 = 2 by norm_num, Real.Gamma_two, mul_one, div_self hg.ne']

theorem constant_691 : 3 * π / 2 * mMinus ^ 2 < 691 := by
  have := mMinus_pos
  calc
    _ ≤ 3 * 3.1416 / 2 * (12.1 : ℝ) ^ 2 := by
      gcongr
      · exact Real.pi_lt_d4.le
      · exact mMinus_lt.le
    _ < _ := by norm_num

theorem constant_52 : 3 * π / 8 * mMinus * mPlus < 52 := by
  have := mMinus_pos
  have := mPlus_pos
  calc
    _ ≤ 3 * 3.1416 / 8 * 12.1 * (3.61 : ℝ) := by
      gcongr
      · exact Real.pi_lt_d4.le
      · exact mMinus_lt.le
      · exact mPlus_lt.le
    _ < _ := by norm_num

theorem constant_610 : 3 * Real.exp 1 / 2 * mMinus ^ 2 < 610 := by
  have := mMinus_pos
  calc
    _ ≤ 3 * 2.72 / 2 * (12.1 : ℝ) ^ 2 := by
      gcongr
      · linarith [Real.exp_one_lt_d9]
      · exact mMinus_lt.le
    _ < _ := by norm_num

theorem constant_b_two : 3 * π / 16 * mPlus ^ 2 < 8 := by
  have := mPlus_pos
  calc
    _ ≤ 3 * 3.1416 / 16 * (3.61 : ℝ) ^ 2 := by
      gcongr
      · exact Real.pi_lt_d4.le
      · exact mPlus_lt.le
    _ < _ := by norm_num

end Stacks.Moment
end
