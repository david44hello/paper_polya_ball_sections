-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.Core
public import Drum.Analysis

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real
open scoped RealInnerProductSpace
namespace Stacks.Packets
variable {d : ℕ} {R : ℕ → ℝ} {w : ℕ → Euc d}

/-- A high carrier turns the radial symbol into its tangential-plane
approximation at bounded offset. The direction may vary with j. -/
theorem norm_shift (hR : Tendsto R atTop atTop) (hw : ∀ j, ‖w j‖ = 1) (ξ : Euc d) :
    Tendsto (fun j => ‖ξ + R j • w j‖ - ⟪ξ + R j • w j, w j⟫) atTop (𝓝 0) := by
  let u j := ξ + R j • w j
  have hd : Tendsto (fun j => ‖u j‖ + ⟪u j,w j⟫) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [hR.eventually (eventually_ge_atTop (b+‖ξ‖))] with j hj
    unfold u
    have h := abs_real_inner_le_norm ξ (w j)
    rw [hw,mul_one] at h
    rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hw]
    linarith [(abs_le.mp h).1,norm_nonneg (ξ + R j • w j)]
  have hlim : Tendsto (fun j => ‖ξ‖^2 / (‖u j‖ + ⟪u j,w j⟫)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hd
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · exact .of_forall fun j => sub_nonneg.mpr ((le_abs_self _).trans
      ((abs_real_inner_le_norm _ _).trans_eq (by rw [hw,mul_one])))
  filter_upwards [hd.eventually_gt_atTop 0] with j hj
  rw [le_div_iff₀ hj]
  unfold u
  rw [mul_comm,← sq_sub_sq,norm_add_sq_real,inner_add_left,real_inner_smul_left,real_inner_smul_right,
    real_inner_self_eq_norm_sq,norm_smul,hw,Real.norm_eq_abs]
  nlinarith [sq_abs (R j),sq_nonneg ⟪ξ,w j⟫]

def residual (t : ℝ) (v ξ : Euc d) :=
  Real.cos (2*π*t*‖ξ‖) - Real.cos (2*π*t*⟪ξ,v⟫)

theorem shift_limit (hR : Tendsto R atTop atTop) (hw : ∀ j, ‖w j‖ = 1)
    (t : ℝ) (ξ : Euc d) :
    Tendsto (fun j => residual t (w j) (ξ + R j • w j)) atTop (𝓝 0) := by
  have h := ((norm_shift hR hw ξ).const_mul (2*π*t)).abs
  rw [mul_zero,abs_zero] at h
  refine squeeze_zero_norm (fun j => ?_) h
  rw [residual,Real.norm_eq_abs,mul_sub]
  exact Real.abs_cos_sub_cos_le _ _

theorem residual_bound (t : ℝ) (v ξ : Euc d) :
    residual t v ξ ^ 2 ≤ 4 := by
  have h : |residual t v ξ| ≤ 2 :=
    (abs_sub _ _).trans ((add_le_add (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)).trans_eq
      (by norm_num))
  simpa only [sq_abs,show (2 : ℝ)^2 = 4 by norm_num] using
    pow_le_pow_left₀ (abs_nonneg _) h 2

theorem carrier_limit (hR : Tendsto R atTop atTop) (hw : ∀ j, ‖w j‖ = 1)
    (t : ℝ) {V : Euc d → ℂ} (hi : Integrable (fun ξ => ‖V ξ‖^2)) :
    Tendsto (fun j => ∫ ξ, residual t (w j) (ξ + R j • w j) ^ 2 * ‖V ξ‖^2)
      atTop (𝓝 0) := by
  have hc (j) : Continuous (fun ξ => residual t (w j) (ξ + R j • w j) ^ 2) := by
    unfold residual
    fun_prop
  rw [← integral_zero (Euc d) ℝ (μ := volume)]
  refine tendsto_integral_of_dominated_convergence _ (fun j =>
    (hc j).aestronglyMeasurable.mul hi.1) (hi.const_mul (4:ℝ))
      (fun j => .of_forall fun ξ => ?_) (.of_forall fun ξ => ?_)
  · rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right (residual_bound _ _ _) (sq_nonneg _)
  simpa using ((shift_limit hR hw t ξ).pow 2).mul_const (‖V ξ‖^2)

end Stacks.Packets
