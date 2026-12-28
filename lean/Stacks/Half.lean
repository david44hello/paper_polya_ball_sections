-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.Means
public import Drum.Proofs.Scale

@[expose] public section
noncomputable section
open MeasureTheory Set Drum
namespace Stacks.Half

/-- On the open tail the half-order layer is bounded from below. The endpoint
at one is omitted because the real power there is defined by zero. -/
theorem half_weight {β t : ℝ} (hβ : 0 < β)
    (ht : Real.exp (-3 / β) ≤ t) (ht' : t < 1) :
    Real.sqrt β / (2 * Real.sqrt 3) ≤ layer (1/2) 1 t := by
  have h : 1 - t ≤ 3 / β := by
    have he := (Real.add_one_le_exp (-3 / β)).trans ht
    rw [neg_div] at he
    linarith
  have hs := Real.sqrt_le_sqrt h
  rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3), le_div_iff₀ (by positivity)] at hs
  have hpos := sub_pos.mpr ht'
  rw [layer, show (1:ℝ)/2 - 1 = -(1/2) by norm_num,
    Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv,
    div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [hs]

/-- Correct a possibly signed gap before restricting the weighted integral.
The correction is charged over the whole interval. -/
theorem weighted_tail {β : ℝ} (hβ : 0 < β) {g e : ℝ → ℝ}
    (hg : IntervalIntegrable g volume 0 1)
    (hwg : IntervalIntegrable (fun t => layer (1/2) 1 t * g t) volume 0 1)
    (hwe : IntervalIntegrable (fun t => layer (1/2) 1 t * e t) volume 0 1)
    (he : ∀ t ∈ Ioc (0 : ℝ) 1, 0 ≤ e t)
    (hge : ∀ t ∈ Ioc (0 : ℝ) 1, 0 ≤ g t + e t) :
    Real.sqrt β / (2 * Real.sqrt 3) * (∫ t in Real.exp (-3 / β)..1, g t) ≤
      (∫ t in (0:ℝ)..1, layer (1/2) 1 t * g t) +
      ∫ t in (0:ℝ)..1, layer (1/2) 1 t * e t := by
  let a := Real.exp (-3 / β)
  let c := Real.sqrt β / (2 * Real.sqrt 3)
  have ha : 0 < a := Real.exp_pos _
  have ha' : a ≤ 1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (by norm_num) hβ.le)
  have hsub : uIcc a 1 ⊆ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le ha', uIcc_of_le zero_le_one]
    exact Icc_subset_Icc ha.le le_rfl
  have hi := hwg.add hwe
  rw [← intervalIntegral.integral_add hwg hwe, ← intervalIntegral.integral_const_mul]
  refine le_trans ?_ (intervalIntegral.integral_mono_interval ha.le ha' le_rfl ?_ hi)
  · apply intervalIntegral.integral_mono_on_of_le_Ioo ha'
      ((hg.mono_set hsub).const_mul c) (hi.mono_set hsub)
    intro t ht
    have ht' : t ∈ Ioc (0:ℝ) 1 := ⟨ha.trans ht.1, ht.2.le⟩
    rw [← mul_add]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (he t ht'))
      (show 0 ≤ c by unfold c; positivity)).trans
      (mul_le_mul_of_nonneg_right (half_weight hβ ht.1.le ht.2) (hge t ht'))
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    dsimp only [Pi.zero_apply]
    rw [← mul_add]
    exact mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (sub_nonneg.mpr ht.2) _))
      (hge t ht)

/-- The beta integral for the full correction in volume units, for any
positive Riesz order. -/
theorem correction_integral (d : ℕ) (hd : 0 < (d : ℝ)/2) (C : ℝ)
    {σ : ℝ} (hσ : 0 < σ) :
    (∫ t in (0:ℝ)..1, layer σ 1 t * (C * weylConst 0 d * t ^ ((d : ℝ)/2 - 1))) =
      weylConst σ d * (C * (((d : ℝ)/2 + σ) / ((d : ℝ)/2))) := by
  calc
    _ = σ * C * weylConst 0 d *
        (∫ t in (0:ℝ)..1, t ^ ((d : ℝ)/2 - 1) * (1 - t) ^ (σ - 1)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => ?_
      dsimp only [layer]
      ring
    _ = _ := by
      rw [Projection.betaScaled zero_lt_one hd hσ, Real.one_rpow, one_mul]
      unfold weylConst
      rw [add_zero, Real.Gamma_one, add_comm 1 σ, Real.Gamma_add_one hσ.ne',
        add_comm 1 ((d : ℝ)/2), Real.Gamma_add_one hd.ne',
        show σ + 1 + (d : ℝ)/2 = (d : ℝ)/2 + σ + 1 by ring,
        Real.Gamma_add_one (add_pos hd hσ).ne']
      have := Real.Gamma_pos_of_pos hd
      field_simp

/-- At unit energy the positive-order Drum deficit is the domain mean deficit. -/
theorem deficit_one (A : Domain) {σ : ℝ} (hσ : 0 < σ) :
    Drum.deficit A.carrier σ 1 = A.meanDeficit σ 1 := by
  simp only [Drum.deficit, riesz, ite_eq_right hσ.ne', Domain.meanDeficit, Domain.size,
    one_pow, Real.one_rpow]

/-- Removing the initial interval costs at most seven times its Weyl power
times the order-one gap. -/
theorem gap_tail (A : Domain) :
    (1 - 7 * Real.exp (-3)) * (weylConst 1 A.dim * A.meanDeficit 1 1) ≤
      ∫ t in Real.exp (-3 / ((A.dim : ℝ)/2))..1, countGap A.carrier t := by
  let β := (A.dim : ℝ)/2
  let a := Real.exp (-3 / β)
  have hd : 0 < A.dim := A.hd
  have hβ : 0 < β := by unfold β; positivity
  have ha : 0 < a := Real.exp_pos _
  have ha' : a ≤ 1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (by norm_num) hβ.le)
  have hpow : a ^ β = Real.exp (-3) := by
    unfold a
    rw [← Real.exp_mul, div_mul_cancel₀ _ hβ.ne']
  have hsmall := primitive_bound upperTrial_heatComparison_proof A.hd A.good ha.le ha'
  rw [hpow, freq_eq_deficit _ _ zero_lt_one, one_pow, deficit_one A zero_lt_one] at hsmall
  obtain ⟨hi, hall⟩ := primitive_gap A.hd A.good zero_lt_one
  rw [Real.one_rpow, mul_one, deficit_one A zero_lt_one] at hall
  have hsub : uIcc a 1 ⊆ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le ha', uIcc_of_le zero_le_one]
    exact Icc_subset_Icc ha.le le_rfl
  have hsum := intervalIntegral.integral_add_adjacent_intervals
    (primitive_gap A.hd A.good ha).1 (hi.mono_set hsub)
  rw [hall] at hsum
  change _ ≤ ∫ t in a..1, countGap A.carrier t
  linarith only [hsmall, hsum]

/-- The order bound from log convexity of Gamma suffices with the extra
one half under the radical. -/
theorem half_ratio (d : ℕ) :
    1 / Real.sqrt ((d : ℝ)/2 + 3/2) ≤ weylConst 1 d / weylConst (1/2) d := by
  have h := weyl_order_bound d (σ := 1/2) (by norm_num) (by norm_num)
  rw [show (1 : ℝ) - 1/2 = 1/2 by norm_num,
    show 1 + (d : ℝ)/2 + 1/2 = (d : ℝ)/2 + 3/2 by ring, ← Real.sqrt_eq_rpow] at h
  rw [div_le_div_iff₀ (by positivity) (weylConst_pos (by norm_num) d), one_mul, mul_comm]
  exact h

/-- The two numerical regimes, using only the weaker order bound. -/
theorem half_lower {β θ r : ℝ} (hβ : 1 ≤ β)
    (hθ : θ ≤ 0.004 ∨ (θ ≤ 0.065 ∧ 15 ≤ β))
    (hr : 1 / Real.sqrt (β + 3/2) ≤ r) :
    1/10 < (1 - 7 * Real.exp (-3)) * (Real.sqrt β / (2 * Real.sqrt 3)) * r -
      θ * ((β + 1/2) / β) := by
  have hb : 0 < β := by linarith
  have hexp : 13/20 ≤ 1 - 7 * Real.exp (-3) := by
    have h3 : 20 < Real.exp 3 := by
      rw [show (3:ℝ) = 3 * 1 by norm_num, Real.exp_ofNat_mul]
      exact lt_of_lt_of_le (by norm_num : (20:ℝ) < (2.7182818283 : ℝ)^3)
        (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 3)
    rw [Real.exp_neg]
    have hi : (Real.exp 3)⁻¹ ≤ (20:ℝ)⁻¹ := by
      simpa only [one_div] using one_div_le_one_div_of_le (by norm_num) h3.le
    linarith
  have hbound (c : ℝ) (hc : (2*c)^2 * 3 * (β + 3/2) ≤ (13/20)^2 * β) :
      c ≤ (1 - 7 * Real.exp (-3)) * (Real.sqrt β / (2 * Real.sqrt 3)) * r := by
    calc
      c ≤ 13/20 * (Real.sqrt β / (2 * Real.sqrt 3)) * (1 / Real.sqrt (β + 3/2)) := by
        rw [mul_one_div, ← mul_div_assoc, le_div_iff₀ (by positivity),
          le_div_iff₀ (by positivity)]
        apply le_of_sq_le_sq _ (by positivity)
        simp only [mul_pow, Real.sq_sqrt (show 0 ≤ β + 3/2 by positivity),
          Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num), Real.sq_sqrt hb.le]
        linarith only [hc]
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right hexp (by positivity)) hr
        (by positivity) (mul_nonneg (le_trans (by norm_num) hexp) (by positivity))
  rcases hθ with ht | ⟨ht, h15⟩
  · have hcost : θ * ((β + 1/2) / β) ≤ 0.006 := by
      rw [← mul_div_assoc, div_le_iff₀ hb]
      linarith only [hβ, ht, mul_le_mul_of_nonneg_right ht hb.le]
    linarith only [hcost, hbound (11/100) (by linarith only [hβ])]
  · have hcost : θ * ((β + 1/2) / β) ≤ 0.068 := by
      rw [← mul_div_assoc, div_le_iff₀ hb]
      linarith only [h15, ht, mul_le_mul_of_nonneg_right ht hb.le]
    linarith only [hcost, hbound (17/100) (by linarith only [h15])]

/-- The heat comparison at unit frequency supplies the sign needed to
add the correction and to multiply the numerical estimate. -/
theorem mean_one_pos (A : Domain) : 0 < A.meanDeficit 1 1 :=
  (A.loss_positive (timeScale_pos A.hd zero_le_one zero_lt_one)).trans_le
    (A.means zero_lt_one le_rfl (r := 1) zero_lt_one).1

/-- The quantitative half-order comparison before bounding the Weyl ratio.
The count hypothesis is imposed only at positive energies through one. -/
theorem half_comparison (A : Domain) (hd : 2 ≤ A.dim) {θ : ℝ} (hθ : 0 ≤ θ)
    (hgap : ∀ t : ℝ, 0 < t → t ≤ 1 →
      -θ * weylConst 0 A.dim * A.meanDeficit 1 1 * t ^ ((A.dim : ℝ)/2 - 1) ≤
        countGap A.carrier t) :
    let β := (A.dim : ℝ)/2
    A.meanDeficit 1 1 *
      ((1 - 7 * Real.exp (-3)) * (Real.sqrt β / (2 * Real.sqrt 3)) *
        (weylConst 1 A.dim / weylConst (1/2) A.dim) - θ * ((β + 1/2) / β)) ≤
      A.meanDeficit (1/2) 1 := by
  intro β
  let F := A.meanDeficit 1 1
  let e := fun t : ℝ => θ * F * weylConst 0 A.dim * t ^ (β - 1)
  have hβ : 1 ≤ β := by
    have hd' : (2 : ℝ) ≤ A.dim := by exact_mod_cast hd
    unfold β
    linarith
  have hb := zero_lt_one.trans_le hβ
  have hF : 0 < F := mean_one_pos A
  have hs : (0 : ℝ) < 1/2 := by norm_num
  have he : ∀ t ∈ Ioc (0 : ℝ) 1, 0 ≤ e t := by
    intro t ht
    exact mul_nonneg (mul_nonneg (mul_nonneg hθ hF.le)
      (weylConst_pos le_rfl A.dim).le) (Real.rpow_nonneg ht.1.le _)
  have hge : ∀ t ∈ Ioc (0 : ℝ) 1, 0 ≤ countGap A.carrier t + e t := by
    intro t ht
    unfold e F β
    linarith only [hgap t ht.1 ht.2]
  have hec : Continuous e :=
    continuous_const.mul (Real.continuous_rpow_const (sub_nonneg.mpr hβ))
  obtain ⟨hwg, hgapInt⟩ := layer_gap A.hd A.good hs zero_lt_one
  have hwe := (layer_int hs 1).mul_continuousOn hec.continuousOn
  have h := weighted_tail hb (primitive_gap A.hd A.good zero_lt_one).1 hwg hwe he hge
  unfold e at h
  rw [hgapInt, Real.one_rpow, mul_one, deficit_one A hs,
    correction_integral A.dim hb (θ * F) hs] at h
  have htail := (mul_le_mul_of_nonneg_left (gap_tail A)
    (show 0 ≤ Real.sqrt β / (2 * Real.sqrt 3) by positivity)).trans h
  have hw := weylConst_pos hs.le A.dim
  apply le_of_mul_le_mul_left _ hw
  calc
    _ = Real.sqrt β / (2 * Real.sqrt 3) *
          ((1 - 7 * Real.exp (-3)) * (weylConst 1 A.dim * F)) -
        weylConst (1/2) A.dim * (θ * F * ((β + 1/2) / β)) := by
      unfold F
      field_simp
    _ ≤ _ := sub_le_iff_le_add.mpr htail

/-- Lemma B7.1, the analytic estimate at unit frequency in the two
permitted ranges of the excess. -/
theorem meanDeficit_half (A : Domain) (hd : 2 ≤ A.dim) {θ : ℝ} (hθ : 0 ≤ θ)
    (hrange : θ ≤ 0.004 ∨ (θ ≤ 0.065 ∧ 15 ≤ (A.dim : ℝ)/2))
    (hgap : ∀ t : ℝ, 0 < t → t ≤ 1 →
      -θ * weylConst 0 A.dim * A.meanDeficit 1 1 * t ^ ((A.dim : ℝ)/2 - 1) ≤
        countGap A.carrier t) :
    A.meanDeficit 1 1 / 10 ≤ A.meanDeficit (1/2) 1 := by
  have hd' : (2 : ℝ) ≤ A.dim := by exact_mod_cast hd
  have hnum := half_lower (by linarith : 1 ≤ (A.dim : ℝ)/2) hrange (half_ratio A.dim)
  rw [← mul_one_div]
  exact (mul_le_mul_of_nonneg_left hnum.le (mean_one_pos A).le).trans
    (half_comparison A hd hθ hgap)

end Stacks.Half
end
