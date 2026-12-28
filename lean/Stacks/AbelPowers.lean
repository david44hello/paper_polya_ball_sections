-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.AbelWeight

@[expose] public section

noncomputable section
namespace Stacks.Abel

open MeasureTheory Filter Set Topology
open scoped ENNReal

/-! The power family in the remark after Proposition A6.1. We use
a = 1/(2γ) and q = 1/β. The arguments below concern the radii alone. -/

namespace Powers

variable {s a q : ℝ}

def jacobian (a q s : ℝ) := a * q * s^(a-1) * (1-s^a)^(q-1)
def density (a q s : ℝ) := 2 * jacobian a q s
def weighted (a q s : ℝ) := √((1-s)/s) * density a q s

theorem complement_pos (ha : 0 < a) (hs : s ∈ Ioo (0 : ℝ) 1) : 0 < 1-s^a :=
  sub_pos.mpr (Real.rpow_lt_one hs.1.le hs.2 ha)

theorem jacobian_pos (ha : 0 < a) (hq : 0 < q) (hs : s ∈ Ioo (0 : ℝ) 1) :
    0 < jacobian a q s :=
  mul_pos (mul_pos (mul_pos ha hq) (Real.rpow_pos_of_pos hs.1 _))
    (Real.rpow_pos_of_pos (complement_pos ha hs) _)

theorem weighted_pos (ha : 0 < a) (hq : 0 < q) (hs : s ∈ Ioo (0 : ℝ) 1) :
    0 < weighted a q s :=
  mul_pos (Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hs.2) hs.1))
    (mul_pos two_pos (jacobian_pos ha hq hs))

def logPart (a q s : ℝ) :=
  (a - 3/2) * Real.log s + (1/2) * Real.log (1-s) + (q-1) * Real.log (1-s^a)

theorem log_weighted (ha : 0 < a) (hq : 0 < q) (hs : s ∈ Ioo (0 : ℝ) 1) :
    Real.log (weighted a q s) = Real.log 2 + Real.log (a*q) + logPart a q s := by
  have hx := hs.1
  have hy := sub_pos.mpr hs.2
  have hz := complement_pos ha hs
  unfold weighted density jacobian logPart
  rw [Real.log_mul (by positivity) (by positivity), Real.log_sqrt (by positivity),
    Real.log_div hy.ne' hx.ne', Real.log_mul two_ne_zero (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_rpow hx, Real.log_rpow hz]
  ring

def logSlope (a q s : ℝ) :=
  (a - 3/2) / s - 1 / (2 * (1-s)) + (1-q) * a * s^(a-1) / (1-s^a)

theorem logPart_deriv (ha : 0 < a) (hs : s ∈ Ioo (0 : ℝ) 1) (q : ℝ) :
    HasDerivAt (logPart a q) (logSlope a q s) s := by
  have hx := hasDerivAt_id' s
  have hp := hx.rpow_const (p := a) (.inl hs.1.ne')
  have h₁ := (hx.log hs.1.ne').const_mul (a-3/2)
  have h₂ := ((hx.const_sub 1).log (sub_pos.mpr hs.2).ne').const_mul (1/2)
  have h₃ := ((hp.const_sub 1).log (complement_pos ha hs).ne').const_mul (q-1)
  convert (h₁.add h₂).add h₃ using 1
  · rfl
  unfold logSlope
  rw [div_mul_eq_div_div]
  ring

/-- Two tangent inequalities. For a below one the tangent at one already
suffices. Above one we apply the convex bound at the reciprocal argument. -/
theorem tangent (ha : 0 < a) (hb : a ≤ 3/2) (hs : s ∈ Ioo (0 : ℝ) 1) :
    a * s^a * (1-s) ≤ (s + (3-2*a)*(1-s)) * (1-s^a) := by
  have hx := hs.1
  have hy := sub_pos.mpr hs.2
  have hz := complement_pos ha hs
  rcases le_total a 1 with hu | hu
  · have ht := rpow_one_add_le_one_add_mul_self
      (show -1 ≤ s-1 by linarith) ha.le hu
    rw [show 1+(s-1) = s by ring] at ht
    calc
      _ ≤ a * (1-s) := by
        rw [mul_right_comm]
        exact mul_le_of_le_one_right (mul_pos ha hy).le (by linarith)
      _ ≤ 1 - s^a := by linarith
      _ ≤ _ := le_mul_of_one_le_left hz.le (by nlinarith [mul_nonneg (sub_nonneg.mpr hu) hy.le])
  · have ht := one_add_mul_self_le_rpow_one_add
      (show -1 ≤ s⁻¹-1 by linarith [inv_pos.mpr hx]) hu
    rw [show 1+(s⁻¹-1) = s⁻¹ by ring, Real.inv_rpow hx.le] at ht
    have hz' := Real.rpow_pos_of_pos hx a
    field_simp at ht
    exact le_trans (show a * s^a * (1-s) ≤ s * (1-s^a) by linarith)
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg (by linarith) hy.le)) hz.le)

theorem logSlope_nonpos (ha : 0 < a) (hb : a ≤ 3/2) (hq : 1/2 ≤ q)
    (hs : s ∈ Ioo (0 : ℝ) 1) : logSlope a q s ≤ 0 := by
  have hx := hs.1
  have hy := sub_pos.mpr hs.2
  have hz := complement_pos ha hs
  have ht := tangent ha hb hs
  have hq' := mul_le_mul_of_nonneg_right (show 1-q ≤ 1/2 by linarith)
    (show 0 ≤ a * s^a * (1-s) by positivity)
  unfold logSlope
  rw [Real.rpow_sub_one hx.ne']
  field_simp
  linarith

theorem weighted_antitone (ha : 0 < a) (hb : a ≤ 3/2) (hq : 1/2 ≤ q) :
    AntitoneOn (weighted a q) (Ioo 0 1) := by
  have h : AntitoneOn (logPart a q) (Ioo 0 1) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioo _ _)
      (fun _ hs => (logPart_deriv ha hs q).continuousAt.continuousWithinAt)
      (fun _ hs => (logPart_deriv ha (interior_subset hs) q).hasDerivWithinAt)
      (fun _ hs => logSlope_nonpos ha hb hq (interior_subset hs))
  intro x hx y hy hxy
  have hq' : 0 < q := by linarith
  rw [← Real.log_le_log_iff (weighted_pos ha hq' hy) (weighted_pos ha hq' hx),
    log_weighted ha hq' hy, log_weighted ha hq' hx]
  exact add_le_add le_rfl (h hx hy hxy)

end Powers

end Stacks.Abel
end
