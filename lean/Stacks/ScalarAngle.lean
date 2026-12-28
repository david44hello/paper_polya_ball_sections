-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis

@[expose] public section

noncomputable section

open Real MeasureTheory Set

namespace Stacks.Scalar

/-! The circular segment estimate. With t = √(1 - x/2), divide the desired
bound by the positive coefficient of arccos t. The derivative of the gap has
one change of sign. This gives a direct alternative to summing a series. -/

def Q (x : ℝ) : ℝ := 17/3 + 23/20*x + 0.0702*x^2

def displacement (t : ℝ) : ℝ := 2*(1-t^2)

def numerator (t : ℝ) : ℝ :=
  2 * displacement t * Q (displacement t) - t * (11 * displacement t - 1)

def denominator (t : ℝ) : ℝ := 1 + 5 * (displacement t)^2

def angleGap (t : ℝ) : ℝ :=
  √(1-t^2) * numerator t / denominator t - arccos t

def signPoly (t : ℝ) : ℝ :=
  -600592 + 688816*t + 2153528*t^2 - 1781760*t^3 - 1885440*t^4 +
    1010880*t^5 + 505440*t^6

/-- Substituting y = t/(1-t) and dividing by t²(1-t)⁴ separates the
positive powers from the negative reciprocal terms in the sign polynomial. -/
def increasingPart (y : ℝ) : ℝ :=
  90872*y^4 + 349360*y^3 + 3569728*y^2 + 1708672*y -
    (600592/y^2 + 2914736/y + 3411272)

theorem signPoly_factor {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    signPoly t = t^2 * (1-t)^4 * increasingPart (t / (1-t)) := by
  have hp := ht.1
  have hn := sub_pos.mpr ht.2
  unfold signPoly increasingPart
  field_simp
  ring

theorem increasingPart_mono {s t : ℝ} (hs : 0 < s) (ht : t < 1) (hst : s ≤ t) :
    increasingPart (s / (1-s)) ≤ increasingPart (t / (1-t)) := by
  have hs' : 0 < 1-s := by linarith
  have ht' : 0 < 1-t := by linarith
  have ht₀ := hs.trans_le hst
  have h : s/(1-s) ≤ t/(1-t) := by gcongr
  unfold increasingPart
  gcongr

def numSlope (t : ℝ) : ℝ :=
  2*(-4*t)*Q (displacement t) + 2 * displacement t *
    ((23/20 + 2*0.0702*displacement t)*(-4*t)) -
    ((11*displacement t - 1) + t*(11*(-4*t)))

def denSlope (t : ℝ) : ℝ := 10*displacement t*(-4*t)

theorem num_deriv (t : ℝ) : HasDerivAt numerator (numSlope t) t := by
  have ht := hasDerivAt_id' t
  have hd : HasDerivAt displacement (-4*t) t := by
    unfold displacement
    convert (((ht.pow 2).const_sub 1).const_mul 2) using 1
    ring
  have hQ : HasDerivAt (fun u => Q (displacement u))
      ((23/20 + 2*0.0702*displacement t)*(-4*t)) t := by
    unfold Q
    convert (((hd.const_mul (23/20)).const_add (17/3)).add
      ((hd.pow 2).const_mul 0.0702)) using 1
    ring
  unfold numerator numSlope
  convert ((hd.const_mul 2).mul hQ).sub (ht.mul ((hd.const_mul 11).sub_const 1)) using 1
  ring

theorem den_deriv (t : ℝ) : HasDerivAt denominator (denSlope t) t := by
  unfold denominator denSlope displacement
  convert ((((((hasDerivAt_id' t).pow 2).const_sub 1).const_mul 2).pow 2).const_mul
    5).const_add 1 using 1
  dsimp only [Pi.pow_apply]
  ring

theorem angle_identity (t : ℝ) :
    (1-t^2)*(numSlope t * denominator t - numerator t * denSlope t) -
      t * numerator t * denominator t + (denominator t)^2 =
      -displacement t * t * (1-t)^2 * signPoly t / 15000 := by
  unfold numSlope denSlope numerator denominator Q displacement signPoly
  ring

theorem denominator_pos (t : ℝ) : 0 < denominator t := by
  unfold denominator
  positivity

theorem angleGap_deriv {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt angleGap
      ((-displacement t * t * (1-t)^2 * signPoly t / 15000) /
        (√(1-t^2) * (denominator t)^2)) t := by
  obtain ⟨h₀, h₁⟩ := ht
  have hu : 0 < 1-t^2 := by nlinarith
  have hd := denominator_pos t
  have hr : HasDerivAt (fun u => √(1-u^2)) (-t / √(1-t^2)) t := by
    convert (((hasDerivAt_id' t).pow 2).const_sub 1).sqrt hu.ne' using 1
    dsimp only [Pi.pow_apply]
    ring
  unfold angleGap
  rw [← angle_identity]
  convert (((hr.mul (num_deriv t)).div (den_deriv t) hd.ne').sub
    (hasDerivAt_arccos (by linarith : t ≠ -1) h₁.ne)) using 1
  dsimp only [Pi.mul_apply]
  field_simp
  linear_combination -(numSlope t * denominator t - numerator t * denSlope t) *
    (sq_sqrt hu.le)

theorem angleGap_continuous : Continuous angleGap := by
  unfold angleGap
  have hn : Continuous numerator := by unfold numerator Q displacement; fun_prop
  have hd : Continuous denominator := by unfold denominator displacement; fun_prop
  fun_prop (disch := exact fun t => (denominator_pos t).ne')

theorem angleGap_zero : 0 ≤ angleGap 0 := by
  norm_num [angleGap, numerator, denominator, displacement, Q]
  linarith [pi_lt_d6]

theorem angleGap_one : angleGap 1 = 0 := by simp [angleGap]

/-- On the increasing side compare with the left endpoint. On the decreasing
side compare with the right endpoint. The location of the maximum is immaterial. -/
theorem angleGap_nonneg {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : 0 ≤ angleGap t := by
  obtain ⟨h₀, h₁⟩ := ht
  rcases h₀.eq_or_lt with rfl | h₀
  · exact angleGap_zero
  rcases h₁.eq_or_lt with rfl | h₁
  · exact angleGap_one.ge
  rcases le_total (increasingPart (t / (1-t))) 0 with h | h
  · have hm : MonotoneOn angleGap (Icc 0 t) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) angleGap_continuous.continuousOn
      · rw [interior_Icc]
        exact fun s hs => (angleGap_deriv (t := s) ⟨hs.1, hs.2.trans h₁⟩).differentiableAt
          |>.differentiableWithinAt
      rw [interior_Icc]
      intro s hs
      have hs' : s ∈ Ioo (0:ℝ) 1 := ⟨hs.1, hs.2.trans h₁⟩
      have hp := hs'.1
      have hx : 0 ≤ displacement s := by
        unfold displacement
        nlinarith [hs'.2]
      have hg : signPoly s ≤ 0 := by
        rw [signPoly_factor hs']
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
          ((increasingPart_mono hp h₁ hs.2.le).trans h)
      rw [(angleGap_deriv hs').deriv]
      apply div_nonneg _ (by positivity)
      apply div_nonneg _ (by norm_num)
      exact mul_nonneg_of_nonpos_of_nonpos
        (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx) hp.le) (by positivity)) hg
    exact angleGap_zero.trans (hm ⟨le_rfl, h₀.le⟩ ⟨h₀.le, le_rfl⟩ h₀.le)
  · have hm : AntitoneOn angleGap (Icc t 1) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) angleGap_continuous.continuousOn
      · rw [interior_Icc]
        exact fun s hs => (angleGap_deriv (t := s) ⟨h₀.trans hs.1, hs.2⟩).differentiableAt
          |>.differentiableWithinAt
      rw [interior_Icc]
      intro s hs
      have hs' : s ∈ Ioo (0:ℝ) 1 := ⟨h₀.trans hs.1, hs.2⟩
      have hp := hs'.1
      have hx : 0 ≤ displacement s := by
        unfold displacement
        nlinarith [hs'.2]
      have hg : 0 ≤ signPoly s := by
        rw [signPoly_factor hs']
        exact mul_nonneg (by positivity) (h.trans (increasingPart_mono h₀ hs.2 hs.1.le))
      rw [(angleGap_deriv hs').deriv]
      apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
      apply div_nonpos_of_nonpos_of_nonneg _ (by norm_num)
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx) hp.le) (by positivity)) hg
    exact angleGap_one.ge.trans (hm ⟨le_rfl, h₁.le⟩ ⟨h₁.le, le_rfl⟩ h₁.le)

/-- The combination of the two circular segments after adding the quadratic
term. The rounded quadratic coefficient is chosen with outward slack. -/
theorem circular_bound {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 2) :
    ((11*x-1) * √(1 - (1-x)^2) + (1+5*x^2)*arccos (1-x))/2 ≤
      √2 * (√x)^3 * Q x := by
  let t := √(1-x/2)
  have ht : 0 ≤ t := sqrt_nonneg _
  have ht2 : t^2 = 1-x/2 := sq_sqrt (by linarith)
  have ht' : t ≤ 1 := by nlinarith
  have hu : 0 ≤ 1-t^2 := by linarith
  have hx2 := sq_sqrt hx
  have hd : displacement t = x := by unfold displacement; linarith
  have ha : arccos (1-x) = 2*arccos t := by
    have he : cos (2*arccos t) = 1-x := by
      rw [cos_two_mul, cos_arccos (by linarith) ht']
      linarith
    rw [← he, arccos_cos (by linarith [arccos_nonneg t])
      (by linarith [arccos_le_pi_div_two.mpr ht])]
  have hr : √(1-(1-x)^2) = 2*t*√(1-t^2) := by
    rw [← sqrt_sq (show 0 ≤ 2*t*√(1-t^2) by positivity), mul_pow, sq_sqrt hu, mul_pow,
      ht2]
    congr 1
    ring
  have hs : √x = √2*√(1-t^2) := by
    rw [← sqrt_mul (by norm_num : (0:ℝ) ≤ 2), ht2, show 2*(1-(1-x/2)) = x by ring]
  have h := angleGap_nonneg (t := t) ⟨ht, ht'⟩
  unfold angleGap at h
  rw [sub_nonneg, le_div_iff₀ (denominator_pos t)] at h
  unfold numerator denominator at h
  rw [hd] at h
  rw [ha, hr, pow_succ (√x) 2, hx2, hs]
  nlinarith only [h, congrArg (fun u : ℝ => u * (x * √(1-t^2) * Q x))
    (sq_sqrt (show (0:ℝ) ≤ 2 by norm_num))]

end Stacks.Scalar


