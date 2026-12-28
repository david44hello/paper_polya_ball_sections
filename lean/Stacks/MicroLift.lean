-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.TubesWave
public import Stacks.GeneralRegion

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Stretch Metric Stacks.Tubes
open scoped ContDiff RealInnerProductSpace
namespace Stacks.Micro
variable {d : ℕ} {D V : Set (Euc d)} {L : Euc d →L[ℝ] Euc d} {a : Euc d} {f : Euc d → ℝ}

/-- Bounded transverse coordinates, independent of the kernel dimension. -/
theorem lift_bound (hV : Bornology.IsBounded V) (L : Euc d →L[ℝ] Euc d) (a : Euc d) :
    ∃ B : ℝ, 0 < B ∧ ∀ x : Euc d, a+L x ∈ closure V → ∃ z : Euc d, ‖z‖ ≤ B ∧ L z = L x := by
  let T := L.toLinearMap.rangeRestrict
  obtain ⟨G,hG⟩ := T.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr L.toLinearMap.surjective_rangeRestrict)
  let A := G.toContinuousLinearMap
  obtain ⟨R,hR,hb⟩ := hV.closure.subset_closedBall_lt 0 a
  refine ⟨‖A‖*R+1,by positivity,fun x hx => ⟨A (T x),?_,?_⟩⟩
  · have ht : ‖T x‖ ≤ R := by
      change ‖L x‖ ≤ R
      simpa [mem_closedBall,dist_eq_norm] using hb hx
    exact (A.le_opNorm _).trans ((mul_le_mul_of_nonneg_left ht (norm_nonneg A)).trans
      (le_add_of_nonneg_right zero_le_one))
  have hh : T (A (T x)) = T x := DFunLike.congr_fun hG (T x)
  exact congrArg Subtype.val hh

def lid (r : ℝ) (x : Euc d) := ramp (‖x‖^2-r^2)

theorem lid_nn (r : ℝ) (x : Euc d) : 0 ≤ lid r x := by
  rcases le_or_gt (‖x‖^2-r^2) 0 with h|h
  · simp [lid,ramp,expNegInvGlue.zero_of_nonpos h]
  exact mul_nonneg h.le (expNegInvGlue.nonneg _)

theorem lid_smooth (r : ℝ) : ContDiff ℝ ∞ (lid r (d := d)) := by
  have hh : ContDiff ℝ ∞ ramp := by unfold ramp;fun_prop
  exact hh.comp ((contDiff_id.norm_sq ℝ).sub contDiff_const)

theorem lid_deriv (r : ℝ) (x v : Euc d) :
    fderiv ℝ (lid r) x v =
      (((‖x‖^2-r^2)⁻¹+1)*expNegInvGlue (‖x‖^2-r^2)) * (2*⟪x,v⟫) := by
  have h := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.sub_const (r^2))
  have hh := (ramp_deriv _).comp_hasFDerivAt x h
  refine (DFunLike.congr_fun hh.fderiv v).trans ?_
  simp [two_smul,two_mul,mul_add]

theorem lid_zero {r : ℝ} {x : Euc d} (hx : ‖x‖ ≤ r) :
    lid r x = 0 ∧ fderiv ℝ (lid r) x = 0 := by
  have h := sub_nonpos.mpr (pow_le_pow_left₀ (norm_nonneg _) hx 2)
  refine ⟨by simp [lid,ramp,expNegInvGlue.zero_of_nonpos h],?_⟩
  ext v
  rw [lid_deriv,expNegInvGlue.zero_of_nonpos h,mul_zero,zero_mul]
  rfl

theorem lid_out {r : ℝ} {x z : Euc d} (hx : r < ‖x‖) (hz : ‖z‖ ≤ r) :
    0 < fderiv ℝ (lid r) x (x-z) := by
  have hr := (norm_nonneg z).trans hz
  have he := sub_pos.mpr ((sq_lt_sq₀ hr (norm_nonneg x)).mpr hx)
  rw [lid_deriv,inner_sub_right,real_inner_self_eq_norm_sq]
  have hu := (abs_real_inner_le_norm x z).trans_lt
    (mul_lt_mul_of_pos_left (hz.trans_lt hx) (hr.trans_lt hx))
  have ha : 0 < ‖x‖^2 - ⟪x,z⟫ := by linarith [le_abs_self ⟪x,z⟫]
  have := expNegInvGlue.pos_of_pos he
  positivity

end Stacks.Micro
