-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.MomentLawBeta

@[expose] public section
noncomputable section

open MeasureTheory Real Set
open scoped ENNReal

namespace Stacks.Moment

open Drum ProbabilityTheory

/-- Polar integration of a radial function on the perpendicular unit ball. -/
theorem chord_polar {n : ℕ} (hn : 0 < n) (F : ℝ → ℝ) :
    (∫ y in Metric.ball (0 : Euc n) 1, F ‖y‖) =
      n * unitBallVol n * ∫ u in Ioo (0 : ℝ) 1, u^(n-1) * F u := by
  let _ : NeZero n := ⟨hn.ne'⟩
  have hi : (Metric.ball (0 : Euc n) 1).indicator (fun y => F ‖y‖) =
      fun y : Euc n => (Iio (1 : ℝ)).indicator F ‖y‖ := by
    funext y
    simp only [Set.indicator, Metric.mem_ball, dist_zero_right, mem_Iio]
  rw [← integral_indicator measurableSet_ball, hi,
    integral_fun_norm_addHaar (volume : Measure (Euc n)) ((Iio (1 : ℝ)).indicator F),
    finrank_euclideanSpace_fin, nsmul_eq_mul, smul_eq_mul]
  have hj : (fun u : ℝ => u^(n-1) • (Iio (1 : ℝ)).indicator F u) =
      (Iio (1 : ℝ)).indicator (fun u => u^(n-1) * F u) := by
    funext u
    by_cases hu : u < 1 <;> simp [Set.indicator, hu]
  rw [hj, setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio, ← mul_assoc]
  rfl

/-- Squared half-length is the decreasing change of variable x = 1 - u². -/
theorem chord_substitution (F : ℝ → ℝ) :
    (∫ x in Ioo (0 : ℝ) 1, F x) =
      ∫ u in Ioo (0 : ℝ) 1, 2*u * F (1-u^2) := by
  let g : ℝ → ℝ := fun u => 1 - u^2
  have hd : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt g (-(2*u)) (Ioo 0 1) u := by
    intro u _
    apply HasDerivAt.hasDerivWithinAt
    simpa [g] using (((hasDerivAt_id' u).pow 2).const_sub 1)
  have hinj : InjOn g (Ioo (0 : ℝ) 1) := by
    intro x hx y hy hxy
    unfold g at hxy
    nlinarith [hx.1, hy.1, mul_pos hx.1 hy.1]
  have him : g '' Ioo (0 : ℝ) 1 = Ioo 0 1 := by
    ext x
    constructor
    · rintro ⟨u, ⟨hu, hu'⟩, rfl⟩
      unfold g
      exact ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨hx, hx'⟩
      have h : 0 < 1 - x := sub_pos.mpr hx'
      refine ⟨√(1 - x), ⟨Real.sqrt_pos.mpr h, (Real.sqrt_lt h.le zero_le_one).mpr ?_⟩, ?_⟩
      · nlinarith
      · unfold g
        rw [Real.sq_sqrt h.le]
        ring
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hinj F
  rw [him] at h
  refine h.trans (setIntegral_congr_fun measurableSet_Ioo ?_)
  intro x hx
  dsimp only [g, smul_eq_mul]
  rw [abs_neg, abs_of_pos (mul_pos (by norm_num) hx.1)]

theorem radial_power {n : ℕ} (hn : 0 < n) {u : ℝ} (hu : 0 < u) :
    u * (u^2)^((n : ℝ)/2 - 1) = u^(n-1) := by
  rw [← Real.rpow_natCast_mul hu.le, ← Real.rpow_natCast u (n-1),
    Nat.cast_sub hn, Nat.cast_one, show (n : ℝ) - 1 =
      1 + ((2 : ℕ) : ℝ) * ((n : ℝ) / 2 - 1) by push_cast; ring,
    Real.rpow_add hu, Real.rpow_one]

theorem chordShape_add_two (n : ℕ) : chordShape (n+2) = (n : ℝ) / 2 := by
  unfold chordShape
  push_cast
  ring

theorem beta_two {b : ℝ} (hb : 0 < b) : beta 2 b = 1 / (b * (b+1)) := by
  have hg := Real.Gamma_pos_of_pos hb
  rw [beta, Real.Gamma_two, show 2 + b = b + 1 + 1 by ring,
    Real.Gamma_add_one (by positivity : b + 1 ≠ 0), Real.Gamma_add_one hb.ne']
  field_simp

theorem chordLaw_radial {n : ℕ} (hn : 0 < n) {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ h, f h ∂chordLaw (n+2)) =
      ((n : ℝ) * (n+2) / 2) *
        ∫ u in Ioo (0 : ℝ) 1, u^(n-1) * ((1-u^2) * f (√(1-u^2))) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [chordLaw_integral (show 2 < n+2 by omega) hf, chordShape_add_two,
    beta_two (half_pos hn'), chord_substitution, one_div, one_div, inv_inv]
  have he : (∫ u in Ioo (0 : ℝ) 1, 2 * u *
      ((1-u^2) * (1-(1-u^2))^((n : ℝ)/2-1) * f (√(1-u^2)))) =
      2 * ∫ u in Ioo (0 : ℝ) 1, u^(n-1) * ((1-u^2) * f (√(1-u^2))) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro u hu
    dsimp only
    rw [sub_sub_cancel, ← radial_power hn hu.1]
    ring
  rw [he]
  ring

end Stacks.Moment
end
