-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Drum.Proofs.IntervalGrid

@[expose] public section

noncomputable section
namespace Stacks.Tubes

open Drum MeasureTheory Set
open scoped ContDiff ENNReal RealInnerProductSpace

open Filter Topology Real

variable {ε a b q : ℝ}

/-- A smooth approximation to the positive part, flat on the negative half-line. -/
def ramp (x : ℝ) : ℝ := x * expNegInvGlue x

theorem ramp_deriv (x : ℝ) :
    HasDerivAt ramp ((x⁻¹ + 1) * expNegInvGlue x) x := by
  have hg : HasDerivAt expNegInvGlue (x⁻¹ ^ 2 * expNegInvGlue x) x := by
    simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 x
  have he := (hasDerivAt_id' x).mul hg
  convert he using 1
  · rfl
  by_cases hx : x = 0
  · simp [hx]
  · field_simp
    ring

theorem ramp_slope (x : ℝ) : |(x⁻¹ + 1) * expNegInvGlue x| ≤ 1 := by
  rcases le_or_gt x 0 with hx | hx
  · simp [expNegInvGlue.zero_of_nonpos hx]
  rw [abs_of_pos (mul_pos (by positivity) (expNegInvGlue.pos_of_pos hx)),
    expNegInvGlue, ite_eq_right hx.not_ge, exp_neg, ← div_eq_mul_inv,
    div_le_iff₀ (exp_pos _), one_mul]
  exact add_one_le_exp _

theorem ramp_lower (x : ℝ) : x - 1 ≤ ramp x := by
  rcases le_or_gt x 0 with hx | hx
  · rw [ramp, expNegInvGlue.zero_of_nonpos hx, mul_zero]
    linarith
  rw [ramp, expNegInvGlue, ite_eq_right hx.not_ge]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) hx.le)
  rw [mul_add, mul_neg, mul_inv_cancel₀ hx.ne']
  linarith

/-- The shifted cutoff vanishes on a neighborhood of zero. Its derivative
has absolute value at most one and its mass error is uniform on [0,1]. -/
def cutoff (ε x : ℝ) : ℝ := ε * ramp ((x-ε)/ε)

theorem cutoff_smooth (ε : ℝ) : ContDiff ℝ ∞ (cutoff ε) := by
  unfold cutoff ramp
  fun_prop

theorem cutoff_zero (he : 0 < ε) {x : ℝ} (hx : x ≤ ε) : cutoff ε x = 0 := by
  have h := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) he.le
  simp [cutoff, ramp, expNegInvGlue.zero_of_nonpos h]

theorem cutoff_slope (he : 0 < ε) (x : ℝ) : |deriv (cutoff ε) x| ≤ 1 := by
  have hd := ((ramp_deriv ((x-ε)/ε)).comp x
    (((hasDerivAt_id' x).sub_const ε).div_const ε)).const_mul ε
  change HasDerivAt (cutoff ε) _ x at hd
  rw [hd.deriv, mul_left_comm, mul_one_div_cancel he.ne', mul_one]
  exact ramp_slope _

theorem cutoff_mass (he : 0 < ε) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    x ^ 2 - 4*ε ≤ cutoff ε x ^ 2 := by
  have hl := mul_le_mul_of_nonneg_left (ramp_lower ((x-ε)/ε)) he.le
  rw [mul_sub, mul_div_cancel₀ _ he.ne', mul_one] at hl
  change x - ε - ε ≤ cutoff ε x at hl
  nlinarith [mul_le_mul_of_nonneg_left hl hx, mul_le_mul_of_nonneg_right hx' he.le,
    sq_nonneg (cutoff ε x - x)]

def wave (a b q ε : ℝ) : ℝ → ℝ :=
  (Ioo a b).indicator (fun t => cutoff ε (sin (q*(t-a))))

theorem wave_inside {x : ℝ} (hx : x ∈ Ioo a b) (q ε : ℝ) :
    wave a b q ε =ᶠ[𝓝 x] (fun t => cutoff ε (sin (q*(t-a)))) := by
  filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
  exact indicator_of_mem ht _

theorem wave_outside (he : 0 < ε) (hq : q*(b-a) = π) {x : ℝ} (hx : x ∉ Ioo a b) :
    wave a b q ε =ᶠ[𝓝 x] (fun _ => 0) := by
  by_cases hc : x ∈ Icc a b
  · have hz : sin (q*(x-a)) = 0 := by
      rcases hc.1.eq_or_lt with h | h
      · simp [← h]
      · have h' := hc.2.eq_or_lt.resolve_right (fun ht => hx ⟨h,ht⟩)
        rw [h', hq, sin_pi]
    have ho : IsOpen {t | sin (q*(t-a)) < ε} := isOpen_lt (by fun_prop) continuous_const
    filter_upwards [ho.mem_nhds (show x ∈ _ from hz.trans_lt he)] with t ht
    by_cases h : t ∈ Ioo a b
    · rw [wave, indicator_of_mem h, cutoff_zero he (le_of_lt ht)]
    · exact indicator_of_notMem h _
  · filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hc] with t ht
    exact indicator_of_notMem (fun h => ht (Ioo_subset_Icc_self h)) _

theorem wave_smooth (he : 0 < ε) (hq : q*(b-a) = π) : ContDiff ℝ ∞ (wave a b q ε) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ Ioo a b
  · exact ((cutoff_smooth ε).comp (show ContDiff ℝ ∞ (fun t => sin (q*(t-a))) by
      fun_prop)).contDiffAt.congr_of_eventuallyEq (wave_inside hx q ε)
  · exact contDiffAt_const.congr_of_eventuallyEq (wave_outside he hq hx)

theorem wave_energy_bound (he : 0 < ε) {x : ℝ} (hx : x ∈ Ioo a b) :
    deriv (wave a b q ε) x ^ 2 ≤ q^2 * cos (q*(x-a)) ^ 2 := by
  have h := (((cutoff_smooth ε).differentiable (by simp) (sin (q*(x-a)))).hasDerivAt.comp
    x ((((hasDerivAt_id' x).sub_const a).const_mul q).sin)).congr_of_eventuallyEq
      (wave_inside hx q ε)
  rw [h.deriv, mul_one, mul_pow, mul_pow]
  have hs := pow_le_pow_left₀ (abs_nonneg _) (cutoff_slope he (sin (q*(x-a)))) 2
  rw [sq_abs, one_pow] at hs
  exact (mul_le_of_le_one_left (by positivity) hs).trans_eq (mul_comm _ _)

theorem wave_mass_bound (he : 0 < ε) (hp : 0 < q) (hq : q*(b-a) = π)
    {x : ℝ} (hx : x ∈ Ioo a b) :
    sin (q*(x-a)) ^ 2 - 4*ε ≤ wave a b q ε x ^ 2 := by
  rw [(wave_inside hx q ε).eq_of_nhds]
  refine cutoff_mass he (sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg hp.le (sub_nonneg.mpr hx.1.le)) ?_) (sin_le_one _)
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_right hx.2.le a) hp.le).trans_eq hq

end Stacks.Tubes
end
