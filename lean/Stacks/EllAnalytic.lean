-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.EllFlight

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real
open scoped RealInnerProductSpace
namespace Stacks.Billiard

variable {d : ℕ}
variable (T : Shape d) (p : State d)

private theorem sqnorm {f : State d → Euc d} (h : AnalyticAt ℝ f p) :
    AnalyticAt ℝ (fun x => ‖f x‖^2) p := by
  simp_rw [← real_inner_self_eq_norm_sq]
  let L : Euc d →L[ℝ] Euc d →L[ℝ] ℝ := innerSL ℝ
  exact (L.analyticAt_bilinear _).comp (h.prod h)

private theorem root {x : ℝ} (hx : 0 < x) : AnalyticAt ℝ Real.sqrt x := by
  refine (((analyticAt_log hx).mul (analyticAt_const (v := (1 / 2 : ℝ)))).rexp').congr ?_
  filter_upwards [lt_mem_nhds hx] with t ht
  rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos ht]
  rfl

theorem bounce_analytic (h : Valid T p) : AnalyticAt ℝ (bounce T) p := by
  have hx : AnalyticAt ℝ (fun y : State d => y.1) p := analyticAt_fst
  have hv : AnalyticAt ℝ (fun y : State d => y.2) p := analyticAt_snd
  have ht : AnalyticAt ℝ (fun y : State d => T y.2) p :=
    (T.toContinuousLinearMap.analyticAt _).comp hv
  have hs : AnalyticAt ℝ (slope T) p := by
    let L : Euc d →L[ℝ] Euc d →L[ℝ] ℝ := innerSL ℝ
    exact (L.analyticAt_bilinear _).comp (hx.prod ht)
  have ha : AnalyticAt ℝ (speed2 T) p := sqnorm p ht
  have hd : AnalyticAt ℝ (discr T) p :=
    (hs.pow 2).add ((analyticAt_const.sub (sqnorm p hx)).mul ha)
  have hr := (root h.discriminant).comp hd
  have htime : AnalyticAt ℝ (time T) p := (hr.sub hs).div ha (speed_pos h.1).ne'
  have hh : AnalyticAt ℝ (hit T) p := hx.add (htime.smul ht)
  have hn : AnalyticAt ℝ (fun y => normal T (hit T y)) p :=
    (T.toContinuousLinearMap.adjoint.analyticAt _).comp hh
  have hi : AnalyticAt ℝ (impulse T) p :=
    (analyticAt_const.mul hr).div (sqnorm p hn)
      (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (normal_nonzero h.wall))).ne'
  exact hh.prod (hv.sub (hi.smul hn))

def site (v x : Euc d) (n : ℕ) := (bounce T)^[n] (x,v)

variable {T p} {v x : Euc d}

theorem valid_site (hv : v ≠ 0) (hx : ‖x‖ < 1) (n : ℕ) :
    Valid T (site T v x n) := by
  induction n with
  | zero => exact ⟨hv,Or.inl hx⟩
  | succ n ih =>
    rw [site,Function.iterate_succ_apply']
    exact ih.advance

theorem analytic_site (T : Shape d) (hv : v ≠ 0) (n : ℕ) :
    AnalyticOnNhd ℝ (fun x => site T v x n) (Metric.ball 0 1) := by
  intro x hx
  induction n with
  | zero => exact analyticAt_id.prod analyticAt_const
  | succ n ih =>
    have hp : ‖x‖ < 1 := by simpa using hx
    have hh := (bounce_analytic T _ (valid_site (T := T) hv hp n)).fun_comp (f := fun x => site T v x n) ih
    simpa only [site,Function.iterate_succ_apply'] using hh

end Stacks.Billiard
