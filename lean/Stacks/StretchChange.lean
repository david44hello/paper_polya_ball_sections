-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.StretchConverse

@[expose] public section

noncomputable section
namespace Stacks.Stretch

open Drum MeasureTheory Filter Set Topology
open scoped ContDiff ENNReal
open Classical

variable {k t u : ℝ}

def ellipticColumn (k t : ℝ) : ℝ → ℝ :=
  (Ioo (-1 : ℝ) 1).indicator (fun y => √(k^2 - t / (1-y^2)))

theorem z_range (k : ℝ) (ht : 0 ≤ t) : z k t ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_right _ _, max_le (sub_le_self _ (mul_nonneg
    (inv_nonneg.mpr (sq_nonneg _)) ht)) zero_le_one⟩

theorem column_bound (hk : 0 < k) (ht : 0 ≤ t) (y : ℝ) :
    ‖ellipticColumn k t y‖ ≤ k := by
  unfold ellipticColumn
  by_cases hy : y ∈ Ioo (-1 : ℝ) 1
  · rw [indicator_of_mem hy, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_iff.mpr ⟨hk.le, sub_le_self _ (div_nonneg ht (inside hy).le)⟩
  · rw [indicator_of_notMem hy, norm_zero]
    exact hk.le

theorem z_identity (hk : 0 < k) (ht : t < k^2) :
    0 < z k t ∧ t = k^2 * (1-z k t) := by
  have h : 0 < 1 - (k^2)⁻¹*t := by
    rw [sub_pos, inv_mul_eq_div, div_lt_iff₀ (by positivity), one_mul]
    exact ht
  rw [z, max_eq_left h.le]
  exact ⟨h, by field_simp; ring⟩

theorem column_outside (hk : 0 < k) (ht : t < k^2) (hu : u ∉ Ioo (-1 : ℝ) 1) :
    ellipticColumn k t (√(z k t) * u) = 0 := by
  obtain ⟨hp, he⟩ := z_identity hk ht
  unfold ellipticColumn
  by_cases hy : √(z k t) * u ∈ Ioo (-1 : ℝ) 1
  · rw [indicator_of_mem hy]
    apply Real.sqrt_eq_zero_of_nonpos
    rw [sub_nonpos, le_div_iff₀ (inside hy), mul_pow, Real.sq_sqrt hp.le]
    have h : 1 ≤ u^2 := le_of_not_gt (fun h => hu (abs_lt.mp ((sq_lt_one_iff_abs_lt_one _).mp h)))
    exact le_trans (mul_le_mul_of_nonneg_left
      (sub_le_sub_left (le_mul_of_one_le_right hp.le h) _) (sq_nonneg k)) he.ge
  · exact indicator_of_notMem hy _

theorem column_inside (hk : 0 < k) (ht : 0 ≤ t) (ht' : t < k^2)
    (hu : u ∈ Ioo (-1 : ℝ) 1) :
    √(z k t) * ellipticColumn k t (√(z k t) * u) = kernel k u t := by
  obtain ⟨hp, he⟩ := z_identity hk ht'
  have hu' : √(z k t) * u ∈ Ioo (-1 : ℝ) 1 := by
    apply abs_lt.mp
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.sqrt_le_one.mpr (z_range k ht).2)).trans_lt
      (abs_lt.mpr hu)
  have hd : 0 < 1 - u^2 * z k t := Real.sqrt_pos.mp (den_pos k hu ht)
  have hz : k^2 - t / (1 - (√(z k t) * u)^2) =
      k^2 * z k t * (1 - u^2) / (1 - u^2 * z k t) := by
    rw [mul_pow, Real.sq_sqrt hp.le, mul_comm (z k t) (u^2)]
    field_simp
    nlinarith only [he]
  rw [ellipticColumn, indicator_of_mem hu', hz, Real.sqrt_div
      (mul_nonneg (by positivity) (inside hu).le), Real.sqrt_mul (by positivity),
    Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq hk.le, kernel, den]
  have hs := Real.sq_sqrt hp.le
  have hs' := Real.sqrt_pos.mpr hd
  field_simp
  rw [hs, mul_comm]

/-- The scalar substitution, including both ends of the support. -/
theorem kernel_change : KernelChange := by
  intro k hk t ht
  by_cases h : k^2 ≤ t
  · have hz : z k t = 0 := by
      rw [z, max_eq_right]
      rw [sub_nonpos, inv_mul_eq_div, le_div_iff₀ (by positivity), one_mul]
      exact h
    simp [elliptic_support k h, kernel, hz]
  have ht' := lt_of_not_ge h
  let r := √(z k t)
  have hr : 0 < r := Real.sqrt_pos.mpr (z_identity hk ht').1
  have hr' : r ≤ 1 := Real.sqrt_le_one.mpr (z_range k ht).2
  constructor
  · have hh : IntegrableOn (fun _ => k) (Ioo (-1 : ℝ) 1) := integrableOn_const (by finiteness)
    apply hh.integrable.mono'
    · unfold kernel den z
      exact Measurable.aestronglyMeasurable (by fun_prop)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      rw [← column_inside hk ht ht' hu, norm_mul, Real.norm_eq_abs,
        abs_of_pos hr]
      exact (mul_le_of_le_one_left (norm_nonneg _) hr').trans (column_bound hk ht _)
  · have hs : ∫ u in Ioo (-1 : ℝ) 1, kernel k u t =
        ∫ u, r * ellipticColumn k t (r * u) := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo (-1 : ℝ) 1)
        (f := fun u => r * ellipticColumn k t (r * u)) (fun u hu => by
          rw [show ellipticColumn k t (r * u) = 0 from column_outside hk ht' hu, mul_zero])]
      exact setIntegral_congr_fun measurableSet_Ioo fun u hu => (column_inside hk ht ht' hu).symm
    rw [hs, integral_const_mul, Measure.integral_comp_mul_left (ellipticColumn k t) r,
      abs_of_pos (inv_pos.mpr hr), smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul,
      ellipticColumn, integral_indicator measurableSet_Ioo]
    rfl

end Stacks.Stretch
end
