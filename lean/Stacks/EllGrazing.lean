-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.EllAnalytic

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real
open scoped RealInnerProductSpace
namespace Stacks.Billiard

variable {d : ℕ}
variable (T : Shape d) (p : State d)

variable {T} {v x : Euc d}

structure Grazing (T : Shape d) (v x : Euc d) : Prop where
  moving : v ≠ 0
  wall : ‖x‖ = 1
  tangent : ⟪x,T v⟫ = 0

theorem grazing (T : Shape d) (hd : 2 ≤ d) (hv : v ≠ 0) : ∃ x, Grazing T v x := by
  have hn := (map_ne_zero_iff T T.injective).mpr hv
  have hh : (ℝ ∙ T v)ᗮ ≠ ⊥ := by
    rw [ne_eq,Submodule.orthogonal_eq_bot_iff]
    intro he
    have hf := finrank_span_singleton (K := ℝ) hn
    rw [he,finrank_top,finrank_euclideanSpace_fin] at hf
    omega
  obtain ⟨u,hu,hp⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hh
  have h := norm_pos_iff.mpr hp
  refine ⟨‖u‖⁻¹ • u,hv,?_,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ h.ne']
  rw [real_inner_smul_left,Submodule.mem_orthogonal_singleton_iff_inner_left.mp hu,mul_zero]

namespace Grazing
variable (h : Grazing T v x)
include h

theorem root : Real.sqrt (discr T (x,v)) = 0 := by
  simp [discr,slope,h.wall,h.tangent]

theorem fix : hit T (x,v) = x := by
  simp [hit,time,h.root,slope,h.tangent]

theorem stationary : bounce T (x,v) = (x,v) := by
  simp [bounce,h.fix,impulse,h.root]

theorem continuous : ContinuousAt (bounce T) (x,v) := by
  have h₁ : Continuous (speed2 T) := by unfold speed2; fun_prop
  have h₂ : Continuous (slope T) := by unfold slope; fun_prop
  have h₃ : Continuous (discr T) := by unfold discr; fun_prop
  have h₄ : ContinuousAt (time T) (x,v) :=
    ((h₃.sqrt.sub h₂).continuousAt.div h₁.continuousAt (speed_pos h.moving).ne')
  have h₅ : ContinuousAt (hit T) (x,v) := by unfold hit; fun_prop
  have h₆ : ContinuousAt (fun p => normal T (hit T p)) (x,v) :=
    T.toContinuousLinearMap.adjoint.continuous.continuousAt.comp h₅
  have hn : ‖normal T (hit T (x,v))‖^2 ≠ 0 := by
    rw [h.fix]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr (normal_nonzero h.wall))
  have h₇ : ContinuousAt (impulse T) (x,v) :=
    (continuous_const.mul h₃.sqrt).continuousAt.div (h₆.norm.pow 2) hn
  exact h₅.prodMk_nhds (continuous_snd.continuousAt.sub (h₇.smul h₆))

theorem converge (n : ℕ) : Tendsto (fun z => site T v z n) (𝓝 x) (𝓝 (x,v)) := by
  induction n with
  | zero => exact tendsto_id.prodMk_nhds tendsto_const_nhds
  | succ n ih =>
    have hv := h.continuous.tendsto.comp ih
    rw [h.stationary] at hv
    simpa only [site,Function.comp_def,Function.iterate_succ_apply'] using hv

theorem acute (n : ℕ) :
    ∀ᶠ z in 𝓝 x, 0 < ⟪normal T (site T v z (n+1)).1,normal T x⟫ := by
  have ht := (T.toContinuousLinearMap.adjoint.continuous.tendsto x).comp (h.converge (n+1)).fst_nhds
  have hs : 0 < ⟪normal T x,normal T x⟫ := by
    rw [real_inner_self_eq_norm_sq]
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (normal_nonzero h.wall))
  exact (ht.inner tendsto_const_nhds).eventually (lt_mem_nhds hs)

theorem decreases (n : ℕ) :
    ∀ᶠ z in 𝓝 x, ‖z‖ < 1 →
      ⟪(site T v z (n+1)).2,normal T x⟫ < ⟪v,normal T x⟫ := by
  have step (m : ℕ) :
      ∀ᶠ z in 𝓝 x, ‖z‖ < 1 →
        ⟪(site T v z (m+1)).2,normal T x⟫ < ⟪(site T v z m).2,normal T x⟫ := by
    filter_upwards [h.acute m] with z hz hv
    have he : site T v z (m+1) = bounce T (site T v z m) :=
      Function.iterate_succ_apply' _ _ _
    rw [he] at hz ⊢
    simp only [bounce,inner_sub_left,real_inner_smul_left] at hz ⊢
    exact sub_lt_self _ (mul_pos (valid_site h.moving hv m).push hz)
  induction n with
  | zero => exact step 0
  | succ n ih =>
    filter_upwards [step (n+1),ih] with z hz hz' hv
    exact (hz hv).trans (hz' hv)

theorem witness (n : ℕ) :
    ∃ z ∈ Metric.ball (0 : Euc d) 1, (site T v z (n+1)).2 ≠ v := by
  have hx : x ∈ closure (Metric.ball (0 : Euc d) 1) := by
    rw [closure_ball _ one_ne_zero,Metric.mem_closedBall,dist_zero_right,h.wall]
  obtain ⟨z,hm,hz⟩ := (mem_closure_iff_frequently.mp hx |>.and_eventually (h.decreases n)).exists
  refine ⟨z,hm,fun he => ?_⟩
  have hh := hz (by simpa using hm)
  rw [he] at hh
  exact lt_irrefl _ hh

end Grazing
end Stacks.Billiard
