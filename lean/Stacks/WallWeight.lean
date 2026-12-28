-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.WallCos

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Real
open scoped ContDiff
namespace Stacks.WallCos

variable {d : ℕ} {k u C : ℝ} {W : ℝ → ℝ}

def cut (d : ℕ) (k u : ℝ) := (Real.sqrt (1-u^2/k^2))^d

theorem cut_error (d : ℕ) (hk : 0 < k) (hu : u ∈ Icc (-k) k) :
    |1 - cut d k u| ≤ (d:ℝ) * (u^2/k^2) := by
  have hz : 0 ≤ u^2/k^2 := by positivity
  have ht : u^2 / k^2 ≤ 1 := (div_le_one (by positivity)).mpr
    (sq_le_sq.mpr (by rw [abs_of_pos hk]; exact abs_le.mpr hu))
  let x := Real.sqrt (1-u^2/k^2)
  have hp : 0 ≤ x := Real.sqrt_nonneg _
  have hl : x ≤ 1 := Real.sqrt_le_one.mpr (sub_le_self _ hz)
  have he : 1-u^2/k^2 ≤ x := calc
    _ = x^2 := (Real.sq_sqrt (sub_nonneg.mpr ht)).symm
    _ ≤ x := by nlinarith
  have hm := one_add_mul_le_pow (show -2 ≤ x-1 from by linarith) d
  rw [add_sub_cancel] at hm
  rw [cut,abs_of_nonneg (sub_nonneg.mpr (pow_le_one₀ hp hl))]
  change 1 - x^d ≤ _
  nlinarith [mul_le_mul_of_nonneg_left he (show 0 ≤ (d:ℝ) from by positivity)]

def peak (k u : ℝ) := k⁻¹ ^ 2 * (1+(k⁻¹*u)^2)⁻¹

theorem peak_eq (hk : 0 < k) (u : ℝ) : peak k u = 1 / (k^2+u^2) := by
  unfold peak
  field_simp

def mass := ∫ u : ℝ, (1+u^2)⁻¹

theorem peak_integrable (hk : 0 < k) : Integrable (peak k) :=
  (integrable_inv_one_add_sq.comp_smul (inv_ne_zero hk.ne')).const_mul _

theorem peak_mass (hk : 0 < k) : (∫ u, peak k u) = mass / k := by
  unfold peak mass
  rw [integral_const_mul,Measure.integral_comp_mul_left (fun u : ℝ => (1+u^2)⁻¹),
    inv_inv,abs_of_pos hk,smul_eq_mul]
  field_simp

theorem weighted_point (d : ℕ) (hk : 0 < k) (hC : 0 ≤ C) {f : ℝ → ℝ}
    (hf : ∀ u, |f u| ≤ C / (1+u^2)) (u : ℝ) :
    |f u - (Icc (-k) k).indicator (fun x => cut d k x * f x) u| ≤
      (2 * (d+1) * C) * peak k u := by
  rw [peak_eq hk,← div_eq_mul_one_div]
  by_cases hu : u ∈ Icc (-k) k
  · have hsq : u^2 ≤ k^2 := sq_le_sq.mpr (by rw [abs_of_pos hk]; exact abs_le.mpr hu)
    rw [indicator_of_mem hu,← one_sub_mul,abs_mul]
    refine (mul_le_mul (cut_error d hk hu) (hf u) (abs_nonneg _) (by positivity)).trans ?_
    calc
      _ = d * C / k^2 * (u^2/(1+u^2)) := by ring
      _ ≤ d * C / k^2 * 1 := mul_le_mul_of_nonneg_left
        ((div_le_one (by positivity)).mpr (by linarith)) (by positivity)
      _ ≤ _ := by
        rw [mul_one,div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith only [mul_le_mul_of_nonneg_left hsq (show 0 ≤ d*C by positivity),
          mul_nonneg hC (sq_nonneg k)]
  · rw [indicator_of_notMem hu,sub_zero]
    have hsq : k^2 ≤ u^2 := sq_le_sq.mpr (by
      rw [abs_of_pos hk]
      exact (lt_of_not_ge (mt abs_le.mp hu)).le)
    apply (hf u).trans
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hsq hC,hC,
      mul_nonneg (show 0 ≤ (d:ℝ) by positivity) (mul_nonneg hC (show 0 ≤ 1+u^2 by positivity))]

def cost (W : ℝ → ℝ) : ℝ :=
  (∫ t, |W t|) + (|deriv W 0| + ∫ t, |deriv (deriv W) t|) / 4

theorem cost_nonneg (W : ℝ → ℝ) : 0 ≤ cost W := by unfold cost; positivity

theorem continuous_transform (hc : Continuous W) (hs : HasCompactSupport W) :
    Continuous (transform W) := by
  unfold transform
  refine continuous_of_dominated (bound := fun t => |W t|) (fun u => by fun_prop)
    (fun u => .of_forall fun t => ?_) (hc.integrable_of_hasCompactSupport hs).abs.integrableOn
    (.of_forall fun t => by fun_prop)
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

theorem weighted (d : ℕ) (hk : 0 < k) (hw : ContDiff ℝ ∞ W) (hs : HasCompactSupport W) :
    |π / 2 * W 0 - ∫ u in Icc (-k) k, cut d k u * transform W u| ≤
      2 * (d+1) * cost W * (mass / k) := by
  obtain ⟨hi,he,_⟩ := inversion hw hs
  have hc : Continuous (fun u => cut d k u * transform W u) := by
    have := continuous_transform hw.continuous hs
    unfold cut
    fun_prop
  have hj := (hc.integrableOn_Icc (a := -k) (b := k) (μ := volume)).integrable_indicator
    measurableSet_Icc
  rw [← he,← integral_indicator measurableSet_Icc,← integral_sub hi hj,← peak_mass hk,
    ← integral_const_mul,← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((peak_integrable hk).const_mul _)
    (.of_forall fun u => ?_)
  rw [Real.norm_eq_abs]
  exact weighted_point d hk (cost_nonneg W) (transform_bound hw hs) u

end Stacks.WallCos
