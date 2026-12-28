-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.OddCausal

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Matrix

namespace Stacks.Odd


open Real
open scoped Convolution

variable {T C : ℝ} {u : ℝ → ℝ}

/-- The causal tail is bounded even at the lower endpoint. -/
theorem norm_tail_le {x : ℝ} (hT : 0 < T) (hx : x ≤ T) : ‖tail x‖ ≤ sinh T := by
  have hs := sinh_nonneg_iff.mpr hT.le
  by_cases hx' : 0 < x
  · have hb : ‖∫ t in Ioo (0 : ℝ) 1, t * sinh (t * x) / √(1 - t ^ 2)‖ ≤
        ∫ t in Ioo (0 : ℝ) 1, sinh T * arcsineDensity 1 1 t := by
      apply norm_integral_le_of_norm_le ((arcsine_integral zero_lt_one zero_lt_one).1.const_mul _)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have ht' := ht.1
      have hs' := sinh_nonneg_iff.mpr (mul_pos ht' hx').le
      have htx := mul_le_of_le_one_left hx'.le ht.2.le
      have ht'' : t * sinh (t * x) ≤ sinh T :=
        (mul_le_of_le_one_left hs' ht.2.le).trans (sinh_le_sinh.mpr (htx.trans hx))
      have hd : denominator 1 1 t = 1 := by unfold denominator; ring
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), arcsineDensity, hd,
        one_mul, div_one, ← mul_div_assoc, mul_one]
      exact div_le_div_of_nonneg_right ht'' (sqrt_nonneg _)
    rw [integral_const_mul, (arcsine_integral zero_lt_one zero_lt_one).2] at hb
    rw [tail, ite_eq_left hx', norm_mul, Real.norm_eq_abs (2 / π), abs_of_pos (by positivity)]
    refine (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2 / π)).trans_eq ?_
    field_simp
  · simp [tail, hx', hs]

/-- An a.e. Volterra inequality implies uniqueness. Maximize the
exponentially weighted primitive, which is continuous even for L¹ data. -/
theorem volterra_zero (hT : 0 < T) (hC : 0 ≤ C) (hu : IntegrableOn u (Ioo 0 T))
    (h : ∀ᵐ x ∂volume.restrict (Ioo 0 T), ‖u x‖ ≤ C * ∫ y in Ioo 0 x, ‖u y‖) :
    u =ᵐ[volume.restrict (Ioo 0 T)] 0 := by
  let F (x : ℝ) := ∫ y in Ioo 0 x, ‖u y‖
  let p := C + 1
  have hp : 0 < p := by unfold p; linarith
  have hf : ContinuousOn F (Icc 0 T) := by
    have hi : IntegrableOn (fun y => ‖u y‖) (Icc 0 T) :=
      (integrableOn_Icc_iff_integrableOn_Ioo).mpr hu.norm
    exact (intervalIntegral.continuousOn_primitive hi).congr
      fun _ _ => integral_Ioc_eq_integral_Ioo.symm
  have hn (x : ℝ) : 0 ≤ F x := integral_nonneg fun _ => norm_nonneg _
  have hc : ContinuousOn (fun x => F x / exp (p * x)) (Icc 0 T) :=
    hf.div (by fun_prop) (fun _ _ => (exp_pos _).ne')
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT.le) hc
  let M := F m / exp (p * m)
  have hM : 0 ≤ M := div_nonneg (hn m) (exp_pos _).le
  have hbound (y : ℝ) (hy : y ∈ Icc 0 T) : F y ≤ M * exp (p * y) :=
    (div_le_iff₀ (exp_pos _)).mp (hmax hy)
  have hmT : Ioo 0 m ⊆ Ioo 0 T := Ioo_subset_Ioo le_rfl hm.2
  have hi : F m ≤ ∫ y in Ioo 0 m, C * M * exp (p * y) := by
    apply integral_mono_ae (hu.mono_set hmT |>.norm)
      ((show Continuous (fun y => C * M * exp (p * y)) by fun_prop).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hmT h,
      ae_restrict_mem measurableSet_Ioo] with y hy hym
    rw [mul_assoc]
    exact hy.trans (mul_le_mul_of_nonneg_left (hbound y (Ioo_subset_Icc_self (hmT hym))) hC)
  rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hm.1,
    intervalIntegral.integral_comp_mul_left exp hp.ne', integral_exp,
    mul_zero, exp_zero, smul_eq_mul, ← div_eq_inv_mul] at hi
  have he : M * exp (p * m) = F m := div_mul_cancel₀ _ (exp_pos _).ne'
  rw [← mul_div_assoc, le_div_iff₀ hp] at hi
  have hm0 : F m = 0 := by
    unfold p at hi he
    nlinarith [mul_nonneg hC hM, congrArg (fun z => C * z) he, hn m]
  have ht0 : F T = 0 := by
    have ht := hbound T ⟨hT.le, le_rfl⟩
    simp [M, hm0] at ht
    exact le_antisymm ht (hn T)
  have hz := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun _ => norm_nonneg _) hu.norm).mp ht0
  filter_upwards [hz] with x hx
  exact norm_eq_zero.mp hx

/-- Order-zero case, given the causal equation with its unit mass
written separately and a.e. vanishing on the negative half-line. -/
theorem causal_zero (hT : 0 < T) (hu : IntegrableOn u (Ioo 0 T))
    (hsupp : u =ᵐ[volume.restrict (Iio 0)] 0)
    (heq : ∀ᵐ x ∂volume.restrict (Ioo 0 T), u x + (tail ⋆ u) x = 0) :
    u =ᵐ[volume.restrict (Ioo 0 T)] 0 := by
  apply volterra_zero hT (sinh_nonneg_iff.mpr hT.le) hu
  filter_upwards [heq, ae_restrict_mem measurableSet_Ioo] with x he hx
  have hconv : (tail ⋆ u) x = ∫ y in Ioo 0 x, tail (x - y) * u y := by
    rw [convolution_lsmul_swap, ← integral_indicator measurableSet_Ioo]
    apply integral_congr_ae
    filter_upwards [(ae_restrict_iff' measurableSet_Iio).mp hsupp,
      Measure.ae_ne volume (0 : ℝ)] with y hy hy0
    change tail (x - y) * u y = _
    by_cases h : y ∈ Ioo 0 x
    · rw [indicator_of_mem h]
    rw [indicator_of_notMem h]
    rcases lt_or_gt_of_ne hy0 with h' | h'
    · rw [hy h', Pi.zero_apply, mul_zero]
    · have : ¬ 0 < x - y := fun hxy => h ⟨h', sub_pos.mp hxy⟩
      simp [tail, this]
  rw [hconv] at he
  conv_lhs => rw [eq_neg_of_add_eq_zero_left he, norm_neg]
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le
    ((hu.mono_set (Ioo_subset_Ioo le_rfl hx.2.le)).norm.const_mul _)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (norm_tail_le hT
    ((sub_le_self x hy.1.le).trans hx.2.le)) (norm_nonneg _)

end Stacks.Odd

end
