-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PatchCost
public import Stacks.SplitVolume

@[expose] public noncomputable section

open Drum Set Metric MeasureTheory Filter Topology
open scoped ContDiff

namespace Stacks.Stretch

variable {d : ℕ} {U V : Domain d}

/-- Bounds on the ambient maps carrying the fixed limit to each member. -/
structure Motion (U V : Domain d) where
  e : Euc d ≃ₜ Euc d
  forward : ContDiff ℝ ∞ e
  backward : ContDiff ℝ ∞ e.symm
  image : e '' U = V
  disp : ∀ z, ‖e z - z‖ ≤ 1
  near : ∀ z, ‖fderiv ℝ (fun w => e w - w) z‖ ≤ 1/2
  second : ∀ z, ‖fderiv ℝ (fderiv ℝ (fun w => e w - w)) z‖ ≤ 1
  jac : ∀ z, |(fderiv ℝ e z).det| ≤ 2

def Motion.close (M : Motion U V) (j : ℕ) : Prop :=
  ∀ i ≤ j, ∀ z, ‖iteratedFDeriv ℝ i (fun w => M.e w - w) z‖ ≤ Bounded.margin j

theorem motions (d j : ℕ) : ∃ n : ℕ, ∀ U V : Domain d, Near U V n →
    ∃ M : Motion U V, M.close j := by
  let I := ContinuousLinearMap.id ℝ (Euc d)
  have hd : |I.det| = 1 := by
    change |LinearMap.det (LinearMap.id : Module.End ℝ (Euc d))| = 1
    simp
  have hc : Continuous (fun A : Bounded.Op d => |A.det|) := ContinuousLinearMap.continuous_det.abs
  obtain ⟨δ,hδ,hnear⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := I)) 1 one_pos
  obtain ⟨n,⟨hn,hj⟩,hl,hs⟩ := (((eventually_ge_atTop 2).and (eventually_ge_atTop j)).and
    ((Bounded.margin_zero.eventually_lt_const hδ).and
      (Bounded.margin_zero.eventually_lt_const (by norm_num : (0:ℝ) < 1/2)))).exists
  refine ⟨n, fun U V H => ?_⟩
  obtain ⟨_,e,_,he,hi,hUV,_,h⟩ := H
  let E : Euc d ≃ₜ Euc d := ⟨e,he.continuous,hi.continuous⟩
  have h₁ (z : Euc d) : ‖fderiv ℝ (fun w => e w - w) z‖ < Bounded.margin n := by
    rw [← norm_iteratedFDeriv_one]
    exact h 1 (by omega) z
  refine ⟨⟨E,he,hi,hUV,?_,fun z => ((h₁ z).trans hs).le,?_,?_⟩,?_⟩
  · intro z
    have h₀ := h 0 (by omega) z
    rw [norm_iteratedFDeriv_zero] at h₀
    exact h₀.le.trans (hs.le.trans (by norm_num))
  · intro z
    rw [← norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv]
    exact (h 2 hn z).le.trans (hs.le.trans (by norm_num))
  · intro z
    have hm := h₁ z
    change ‖fderiv ℝ (fun w => e w - id w) z‖ < _ at hm
    rw [fderiv_fun_sub (he.differentiable (by simp) z) differentiableAt_id, fderiv_id] at hm
    have hr : dist (fderiv ℝ e z) I < δ := by rw [dist_eq_norm]; exact hm.trans hl
    have ht := hnear hr
    rw [hd, Real.dist_eq] at ht
    change |(fderiv ℝ e z).det| ≤ 2
    linarith [(le_abs_self _).trans_lt ht]
  · intro i hi z
    exact (h i (hi.trans hj) z).le.trans (one_div_le_one_div_of_le (by positivity) (by gcongr))

namespace Motion

variable (M : Motion U V)

theorem reverse_lip : LipschitzWith 2 M.e.symm := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  let a := M.e.symm x
  let b := M.e.symm y
  have hd : Differentiable ℝ (fun w => M.e w - w) := (M.forward.differentiable (by simp)).sub
    differentiable_id
  have hh := convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun w _ => hd w) (fun w _ => M.near w) (mem_univ b) (mem_univ a)
  have he : M.e a - a - (M.e b - b) = (x-y) - (a-b) := by
    rw [show M.e a = x from M.e.apply_symm_apply _,show M.e b = y from M.e.apply_symm_apply _]
    abel
  rw [he,norm_sub_rev] at hh
  simp only [NNReal.coe_ofNat,dist_eq_norm]
  change ‖a-b‖ ≤ _
  linarith [norm_sub_norm_le (a-b) (x-y)]

theorem reverse_norm (x : Euc d) : ‖fderiv ℝ M.e.symm x‖ ≤ 2 := by
  simpa using norm_fderiv_le_of_lipschitz ℝ (x₀ := x) M.reverse_lip

theorem forward_lip (a b : Euc d) :
    ‖fderiv ℝ M.e a - fderiv ℝ M.e b‖ ≤ dist a b := by
  have h : ContDiff ℝ ∞ (fun w => M.e w - id w) := M.forward.sub contDiff_id
  have h' : ContDiff ℝ ∞ (fderiv ℝ (fun w => M.e w - id w)) := h.fderiv_right (by simp)
  have hv := convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun w _ => h'.differentiable (by simp) w) (fun w _ => M.second w)
    (mem_univ b) (mem_univ a)
  rw [fderiv_fun_sub (M.forward.differentiable (by simp) a) differentiableAt_id,
    fderiv_fun_sub (M.forward.differentiable (by simp) b) differentiableAt_id,
    fderiv_id, fderiv_id,sub_sub_sub_cancel_right,one_mul] at hv
  rwa [dist_eq_norm]

def A (x : Euc d) := fderiv ℝ M.e (M.e.symm x)
def R (x : Euc d) := fderiv ℝ M.e.symm x

theorem left (x y : Euc d) : M.R x (M.A x y) = y := by
  have hh := (M.backward.differentiable (by simp) (M.e (M.e.symm x))).hasFDerivAt.comp
    (M.e.symm x) (M.forward.differentiable (by simp) _).hasFDerivAt
  rw [M.e.apply_symm_apply,show M.e.symm ∘ M.e = id by ext; simp] at hh
  exact DFunLike.congr_fun (hh.unique (hasFDerivAt_id _)) y

theorem right (x y : Euc d) : M.A x (M.R x y) = y := by
  have hh := (M.forward.differentiable (by simp) (M.e.symm x)).hasFDerivAt.comp x
    (M.backward.differentiable (by simp) _).hasFDerivAt
  rw [show M.e ∘ M.e.symm = id by ext; simp] at hh
  exact DFunLike.congr_fun (hh.unique (hasFDerivAt_id _)) y

theorem reverse_variation (x y : Euc d) :
    ‖M.R x - M.R y‖ ≤ 8 * dist x y := by
  have he : M.R x - M.R y = (M.R x).comp ((M.A y - M.A x).comp (M.R y)) := by
    apply ContinuousLinearMap.ext
    intro z
    change M.R x z - M.R y z = M.R x (M.A y (M.R y z) - M.A x (M.R y z))
    rw [M.right,map_sub,M.left]
  have ha : ‖M.A y - M.A x‖ ≤ 2 * dist x y := by
    rw [norm_sub_rev]
    exact (M.forward_lip _ _).trans (by simpa using M.reverse_lip.dist_le_mul x y)
  rw [he]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  calc
    _ ≤ 2 * ((2 * dist x y) * 2) := mul_le_mul (M.reverse_norm x)
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul ha (M.reverse_norm y)
        (norm_nonneg _) (by positivity))) (norm_nonneg _) (by norm_num)
    _ = _ := by ring

end Motion
end Stacks.Stretch
