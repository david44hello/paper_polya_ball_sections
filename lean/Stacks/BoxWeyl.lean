-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.BoxLinear

@[expose] public noncomputable section

open Drum Set MeasureTheory Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace Stacks.Boxes
open Stretch Infimum
variable {d : ℕ} {U : Set (Euc d)} {A : ℕ → Stretch.Map d} {E k : ℝ}

def Expands (A : ℕ → Stretch.Map d) : Prop :=
  Tendsto (fun j => ‖(A j).symm.toContinuousLinearMap‖) atTop (𝓝 0)

/-- Exhausting the patch by compact trials costs vanishing relative energy
whenever the shortest length tends to infinity. -/
theorem moment_ratio_limit (hd : 1 ≤ d) (hu : IsBoundedPosOpen U) (hA : Expands A) (hk : 0 < k) :
    Tendsto (fun j => riesz (A j '' U) 1 (k^2) /
      (weylConst 1 d * k ^ ((d : ℝ) + 2 * 1)) / jac (A j)) atTop (𝓝 (vol U)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨v,hv,h⟩ := trial_volume hu.isFiniteVolOpen ha
    let c := 6 * timeScale d 1 k * (1+1)
    have hc : 0 ≤ c := by have := timeScale_pos hd zero_le_one hk; unfold c; positivity
    have ht := (tendsto_const_nhds (x := ∫ x in U, clipSq 1 (v x))).sub
      (((hA.pow 2).mul_const (energy v)).const_mul c)
    simp only [zero_pow (by decide : 2 ≠ 0),zero_mul,mul_zero,sub_zero] at ht
    filter_upwards [ht.eventually_const_lt h] with j hj
    rw [lt_div_iff₀ (jac_pos _)]
    have hm := upperTrial_proof hd (good_map (A j) hu).isFiniteVolOpen hk le_rfl
      _ (test_map (A j) hv) 1 one_pos
    rw [clip _ hu.1] at hm
    refine lt_of_lt_of_le ?_ hm
    have hmul := mul_lt_mul_of_pos_right hj (jac_pos (A j))
    have hb := mul_le_mul_of_nonneg_left (energy_bound (A j) hv) hc
    change _ < _ - c * _
    linarith only [hmul,hb]
  · intro b hb
    refine Eventually.of_forall fun j => ?_
    have hh := (upperTrial_heatComparison_proof hd (good_map (A j) hu).isFiniteVolOpen
      hk (le_refl (1 : ℝ))).1
    have hl := sub_nonneg.mp
      ((loss_nonneg _ (timeScale_pos hd zero_le_one hk).le).trans hh)
    rw [volume_map] at hl
    rw [div_lt_iff₀ (jac_pos _),mul_comm b]
    exact hl.trans_lt (mul_lt_mul_of_pos_left hb (jac_pos _))

def average (A : Stretch.Map d) (U : Set (Euc d)) (E : ℝ) :=
  rieszMean 1 (A '' U) E / jac A

theorem average_limit (hd : 1 ≤ d) (hu : IsBoundedPosOpen U) (hA : Expands A) (he : 0 < E) :
    Tendsto (fun j => average (A j) U E) atTop (𝓝 (principal U E)) := by
  have hs := Real.sqrt_pos.mpr he
  have h := moment_ratio_limit hd hu hA hs
  have hp := weylConst_pos (σ := 1) zero_le_one d
  refine ((h.mul_const (weylConst 1 d)).mul_const (E ^ ((d : ℝ)/2 + 1))).congr'
    (Eventually.of_forall fun j => ?_)
  have hr : (√E)^((d : ℝ) + 2 * 1) = E ^ ((d : ℝ)/2 + 1) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul he.le]
    congr 1
    ring
  simp only [average,hr,Real.sq_sqrt he.le,riesz, one_ne_zero, ite_false]
  field_simp

theorem support (hd : 1 ≤ d) (hu : IsBoundedPosOpen U) (A : Stretch.Map d) (E t : ℝ) :
    (dirichletCount (A '' U) E : ℝ) / jac A * (t-E) ≤ average A U t - average A U E := by
  have h := moment_support hd (good_map A hu).isFiniteVolOpen one_pos E t
  simp only [one_pow,one_mul,div_one,moment] at h
  rw [average,average,← sub_div,div_mul_eq_mul_div,mul_comm]
  exact div_le_div_of_nonneg_right h (jac_pos A).le

/-- Anisotropic longitudinal Weyl limit, for arbitrary relative rates. -/
theorem longitudinal (hd : 1 ≤ d) (hu : IsBoundedPosOpen U) (hA : Expands A) (he : 0 < E) :
    Tendsto (fun j => (dirichletCount (A j '' U) E : ℝ) / jac (A j)) atTop
      (𝓝 (c d * E ^ ((d : ℝ)/2) * vol U)) := by
  have hdv := principal_deriv U he
  have hs {t : ℝ} (ht : 0 < t) :
      Tendsto (fun j => slope (average (A j) U) E t) atTop (𝓝 (slope (principal U) E t)) := by
    simp only [slope_def_field]
    exact ((average_limit hd hu hA ht).sub (average_limit hd hu hA he)).div_const _
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨t, ht, h⟩ := (Eventually.and (eventually_mem_set.mpr (Ioo_mem_nhdsLT he))
      ((hdv.tendsto_slope.mono_left (nhdsLT_le_nhdsNE E)).eventually_const_lt ha)).exists
    filter_upwards [(hs ht.1).eventually_const_lt h] with j hj
    apply hj.trans_le
    rw [slope_def_field, div_le_iff_of_neg (sub_neg.mpr ht.2)]
    exact support hd hu (A j) E t
  · intro b hb
    obtain ⟨t, ht, h⟩ := (Eventually.and
      (eventually_mem_set.mpr (show Ioi E ∈ 𝓝[>] E from self_mem_nhdsWithin))
      ((hdv.tendsto_slope.mono_left (nhdsGT_le_nhdsNE E)).eventually_lt_const hb)).exists
    change E < t at ht
    filter_upwards [(hs (he.trans ht)).eventually_lt_const h] with j hj
    apply lt_of_le_of_lt _ hj
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr ht)]
    exact support hd hu (A j) E t

end Stacks.Boxes
