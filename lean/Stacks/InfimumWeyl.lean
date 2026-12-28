-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.StretchProfiles
public import Stacks.Means
public import Drum.Proofs.Scale
public import Stacks.Separation
public import Stacks.ProfileMany

@[expose] public section

noncomputable section
namespace Stacks.Infimum

open Drum MeasureTheory Filter Set Topology Stacks.Stretch
open scoped ENNReal ContDiff
open Classical

/-!
## Counting the modes on one longitudinal patch

The lower bracket uses general open patches. The companion's trial
estimate gives the first Riesz moment asymptotic on each patch by
cutting off the constant one on large compact subsets. Convexity
then bounds the closed count between two difference quotients.
-/

variable {d : ℕ} {U : Set (Euc d)}

/-- Cut off the constant one on a compact subset. -/
theorem trial_volume (hu : IsFiniteVolOpen U) {a : ℝ} (ha : a < vol U) :
    ∃ v ∈ testFunctions U, a < ∫ x in U, clipSq 1 (v x) := by
  have hmax : max a 0 < vol U := max_lt ha hu.vol_pos
  obtain ⟨K, hku, hk, hv⟩ := hu.1.measurableSet.exists_lt_isCompact_of_ne_top hu.2.2.ne
    ((ENNReal.ofReal_lt_iff_lt_toReal (le_max_right a 0) hu.2.2.ne).mpr hmax)
  obtain ⟨W, ho, hi, hs, hc⟩ := exists_open_between_and_isCompact_closure hk hu.1 hku
  obtain ⟨v, hd, _, he, hone⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) ho hk.isClosed hi
  have hv' : a < (volume K).toReal :=
    (le_max_left a 0).trans_lt
      ((ENNReal.ofReal_lt_iff_lt_toReal (le_max_right a 0) hk.measure_lt_top.ne).mp hv)
  have hf : v ∈ testFunctions U := ⟨hd, by rw [HasCompactSupport, tsupport, he]; exact hc,
    by rw [tsupport, he]; exact hs⟩
  have hint : Integrable (fun x => clipSq 1 (v x)) :=
    (continuous_const.min (continuous_const.mul (hd.continuous.pow 2))).integrable_of_hasCompactSupport
      (hf.2.1.comp_left (g := clipSq 1) (by simp [clipSq]))
  refine ⟨v, hf, hv'.trans_le ?_⟩
  rw [← Measure.real, ← integral_indicator_one hk.measurableSet,
    ← integral_indicator hu.1.measurableSet]
  apply integral_mono ((integrable_indicator_iff hk.measurableSet).mpr
    (integrableOn_const hk.measure_lt_top.ne)) (hint.indicator hu.1.measurableSet)
  intro x
  by_cases hx : x ∈ K
  · rw [indicator_of_mem hx, indicator_of_mem (hku hx), (hone x).mp hx]
    change (1 : ℝ) ≤ _
    norm_num [clipSq]
  · rw [indicator_of_notMem hx]
    exact indicator_nonneg (fun _ _ => by unfold clipSq; positivity) _

/-- First moment Weyl law on any finite-volume open set. -/
theorem moment_ratio (hd : 1 ≤ d) (hu : IsFiniteVolOpen U) :
    Tendsto (fun k : ℝ => riesz U 1 (k^2) / (weylConst 1 d * k ^ ((d : ℝ) + 2 * 1)))
      atTop (𝓝 (vol U)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨v, hv, h⟩ := trial_volume hu ha
    have ht : Tendsto (fun k : ℝ => timeScale d 1 k) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop (by decide : 2 ≠ 0)).const_mul_atTop (by norm_num : (0 : ℝ) < 12))
    have hlim := (tendsto_const_nhds (x := ∫ x in U, clipSq 1 (v x))).sub
      (((ht.const_mul 6).mul_const (1 + 1)).mul_const (energy v))
    simp only [mul_zero, zero_mul, sub_zero] at hlim
    filter_upwards [hlim.eventually_const_lt h, eventually_gt_atTop (0 : ℝ)] with k hk hk'
    exact hk.trans_le (upperTrial_proof hd hu hk' le_rfl v hv 1 one_pos)
  · intro b hb
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
    have hh := (upperTrial_heatComparison_proof hd hu hk (le_refl (1 : ℝ))).1
    exact lt_of_le_of_lt (sub_nonneg.mp
      ((loss_nonneg U (timeScale_pos hd zero_le_one hk).le).trans hh)) hb

def moment (U : Set (Euc d)) (r E : ℝ) :=
  rieszMean 1 U (r^2 * E) / r^(d + 2)

def principal (U : Set (Euc d)) (E : ℝ) :=
  vol U * weylConst 1 d * E ^ ((d : ℝ)/2 + 1)

theorem moment_limit (hd : 1 ≤ d) (hu : IsFiniteVolOpen U) {E : ℝ} (he : 0 < E) :
    Tendsto (fun r => moment U r E) atTop (𝓝 (principal U E)) := by
  have h := (moment_ratio hd hu).comp
    (tendsto_id.atTop_mul_const (Real.sqrt_pos.mpr he))
  refine ((h.mul_const (weylConst 1 d)).mul_const (E ^ ((d : ℝ)/2 + 1))).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hl : (r * √E) ^ ((d : ℝ) + 2 * 1) = r^(d + 2) * E ^ ((d : ℝ)/2 + 1) := by
    rw [Real.mul_rpow hr.le (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
      ← Real.rpow_mul he.le, show (1 : ℝ)/2 * (d + 2 * 1) = (d : ℝ)/2 + 1 by ring,
      show (d : ℝ) + 2 * 1 = ↑(d + 2) by push_cast; ring, Real.rpow_natCast]
  have hp := weylConst_pos (σ := 1) zero_le_one d
  simp only [Function.comp_apply, id_eq, riesz, one_ne_zero, ite_false, hl, mul_pow,
    Real.sq_sqrt he.le, moment]
  field_simp

theorem first_sum (D : Stacks.Domain) (E : ℝ) {s : Finset ℕ} (hs : D.active E ⊆ s) :
    rieszMean 1 D.carrier E = ∑ j ∈ s, max (E - dirichletEig0 D.carrier j) 0 := by
  rw [rieszMean, ite_eq_right D.inhabited_set.ne_empty, tsum_eq_sum (s := s)]
  · simp
  intro j hj
  have he := le_of_not_gt (mt (fun h => hs (D.mem_active.mpr h)) hj)
  rw [Real.rpow_one, max_eq_right (sub_nonpos.mpr he)]

theorem moment_support (hd : 1 ≤ d) (hu : IsFiniteVolOpen U) {r : ℝ} (hr : 0 < r)
    (E t : ℝ) :
    (t-E) * (dirichletCount U (r^2 * E) : ℝ) / r^d ≤ moment U r t - moment U r E := by
  let D : Stacks.Domain := ⟨d, hd, U, hu⟩
  let s := Finset.range (dirichletCount U (r^2 * E))
  have hs : D.active (r^2 * E) ⊆ s := fun j hj =>
    (Separation.mem_count D _ j).mpr (D.mem_active.mp hj).le
  let S := s ∪ D.active (r^2 * t)
  have he : (r^2 * t-r^2 * E) * s.card ≤
      rieszMean 1 U (r^2 * t) - rieszMean 1 U (r^2 * E) := by
    rw [first_sum D _ (show D.active (r^2 * t) ⊆ S from Finset.subset_union_right),
      first_sum D _ hs]
    apply le_sub_iff_add_le.mpr
    rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
    refine le_trans (Finset.sum_le_sum fun j hj => ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg (show s ⊆ S from Finset.subset_union_left)
        (fun _ _ _ => le_max_right _ _))
    rw [max_eq_left (sub_nonneg.mpr ((Separation.mem_count D _ j).mp hj))]
    apply le_max_of_le_left
    linarith
  simp only [s, Finset.card_range] at he
  rw [moment, moment, ← sub_div, div_le_div_iff₀ (by positivity) (by positivity), pow_add]
  apply le_trans _ (mul_le_mul_of_nonneg_right he (pow_pos hr d).le)
  exact le_of_eq (by ring)

theorem principal_deriv (U : Set (Euc d)) {E : ℝ} (he : 0 < E) :
    HasDerivAt (principal U) (c d * E ^ ((d : ℝ)/2) * vol U) E := by
  have hp : 0 < (d : ℝ)/2 + 1 := by positivity
  have h := ((hasDerivAt_id' E).rpow_const (p := (d : ℝ)/2 + 1)
    (.inl he.ne')).const_mul (vol U * weylConst 1 d)
  rw [one_mul, add_sub_cancel_right, weyl_one] at h
  unfold principal
  rw [Profile.c_eq_weylConst, weyl_one]
  convert! h using 1
  field_simp

/-- Difference quotients from both sides include the closed spectral cutoff. -/
theorem count_limit (hd : 1 ≤ d) (hu : IsFiniteVolOpen U) {E : ℝ} (he : 0 < E) :
    Tendsto (fun r : ℝ => (dirichletCount (dilateSet r U) E : ℝ) / r^d) atTop
      (𝓝 (c d * E ^ ((d : ℝ)/2) * vol U)) := by
  have hdv := principal_deriv U he
  have hs {t : ℝ} (ht : 0 < t) :
      Tendsto (fun r => slope (moment U r) E t) atTop (𝓝 (slope (principal U) E t)) := by
    simp only [slope_def_field]
    exact ((moment_limit hd hu ht).sub (moment_limit hd hu he)).div_const _
  have hl (r : ℝ) (hr : 0 < r) (t : ℝ) :
      (dirichletCount (dilateSet r U) E : ℝ) / r^d * (t-E) ≤
        moment U r t - moment U r E := by
    rw [dirichletCount_dilateSet hr, mul_comm, ← mul_div_assoc]
    exact moment_support hd hu hr E t
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨t, ht, h⟩ := (Eventually.and (eventually_mem_set.mpr (Ioo_mem_nhdsLT he))
      ((hdv.tendsto_slope.mono_left (nhdsLT_le_nhdsNE E)).eventually_const_lt ha)).exists
    filter_upwards [(hs ht.1).eventually_const_lt h,
      eventually_gt_atTop (0 : ℝ)] with r hr hr'
    apply hr.trans_le
    rw [slope_def_field, div_le_iff_of_neg (sub_neg.mpr ht.2)]
    exact hl r hr' t
  · intro b hb
    obtain ⟨t, ht, h⟩ := (Eventually.and
      (eventually_mem_set.mpr (show Ioi E ∈ 𝓝[>] E from self_mem_nhdsWithin))
      ((hdv.tendsto_slope.mono_left (nhdsGT_le_nhdsNE E)).eventually_lt_const hb)).exists
    change E < t at ht
    filter_upwards [(hs (he.trans ht)).eventually_lt_const h,
      eventually_gt_atTop (0 : ℝ)] with r hr hr'
    apply lt_of_le_of_lt _ hr
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr ht)]
    exact hl r hr' t

end Stacks.Infimum
end
