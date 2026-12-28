-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.BoundedMaps

@[expose] public section

noncomputable section
namespace Stacks.Bounded

open Drum Stacks.Stretch MeasureTheory Filter Set Topology
open Classical

variable {d : ℕ}

def margin (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem margin_pos (n : ℕ) : 0 < margin n := by unfold margin; positivity

theorem margin_zero : Tendsto margin atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- The order-zero bound is global, so it also controls the displacement
at the inverse image of every point of the inner ball. -/
theorem near_balls {U : Stretch.Domain d} {n : ℕ} (h : Near (ball d) U n) :
    Metric.ball 0 (1 - margin n) ⊆ U ∧ U ⊆ Metric.ball 0 (1 + margin n) := by
  obtain ⟨_, e, _, _, _, he, _, hb⟩ := h
  have disp (v : Euc d) : dist (e v) v < margin n := by
    have hv := hb 0 (Nat.zero_le _) v
    rw [norm_iteratedFDeriv_zero, ← dist_eq_norm] at hv
    exact hv
  rw [← he]
  constructor
  · intro v hv
    refine ⟨e.symm v, ?_, e.apply_symm_apply v⟩
    have hd := disp (e.symm v)
    rw [e.apply_symm_apply, dist_comm] at hd
    apply Metric.mem_ball.mpr
    exact (dist_triangle _ v _).trans_lt ((add_lt_add hd (Metric.mem_ball.mp hv)).trans_eq
      (add_sub_cancel _ _))
  · rintro _ ⟨v, hv, rfl⟩
    apply Metric.mem_ball.mpr
    exact (dist_triangle _ v _).trans_lt ((add_lt_add (disp v) (Metric.mem_ball.mp hv)).trans_eq
      (add_comm _ _))

theorem vol_ball (d : ℕ) {r : ℝ} (hr : 0 < r) :
    vol (Metric.ball (0 : Euc d) r) = r ^ d * vol (ball d) := by
  rw [vol, Measure.addHaar_ball_of_pos _ _ hr, finrank_euclideanSpace_fin,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
  rfl

/-- Volume convergence at the ball without any subsequence selection. -/
theorem volume_limit {x : ℕ → Test d} (h : Limit x (ball d)) :
    Tendsto (fun j => vol (x j).U) atTop (𝓝 (vol (ball d))) := by
  have hl : Tendsto (fun n => (1 - margin n) ^ d * vol (ball d)) atTop
      (𝓝 (vol (ball d))) := by
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub margin_zero).pow d).mul_const
      (vol (ball d))
  have hu : Tendsto (fun n => (1 + margin n) ^ d * vol (ball d)) atTop
      (𝓝 (vol (ball d))) := by
    simpa using ((margin_zero.const_add 1).pow d).mul_const (vol (ball d))
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun b hb => ?_⟩
  · obtain ⟨n, hn, hp⟩ := ((hl.eventually_const_lt ha).and
      (margin_zero.eventually_lt_const zero_lt_one)).exists
    rw [← vol_ball d (sub_pos.mpr hp)] at hn
    filter_upwards [h.conv n] with j hj
    exact hn.trans_le (ENNReal.toReal_mono (x j).hU.2.1.measure_lt_top.ne
      (measure_mono (near_balls hj).1))
  · obtain ⟨n, hn⟩ := (hu.eventually_lt_const hb).exists
    rw [← vol_ball d (add_pos one_pos (margin_pos n))] at hn
    filter_upwards [h.conv n] with j hj
    exact lt_of_le_of_lt (ENNReal.toReal_mono measure_ball_lt_top.ne
      (measure_mono (near_balls hj).2)) hn

theorem vol_image (A : Op d) (U : Stretch.Domain d) :
    vol (A '' U) = |A.det| * vol U := by
  rw [vol, Measure.addHaar_image_continuousLinearMap, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _)]
  rfl

theorem weight_image (a : Test d) :
    a.weight = |a.A.toContinuousLinearMap.det| * vol a.U * a.k ^ d := by
  change vol (a.A.toContinuousLinearMap '' a.U) * a.k ^ d = _
  rw [vol_image]

theorem weight_normalized (a : Test d) :
    a.weight = |(normalized a).det| * vol a.U * a.freq ^ d := by
  rw [weight_image, Test.freq, mul_pow]
  have hs := a.short_pos
  have hdet : (normalized a).det = a.short⁻¹ ^ d * a.A.toContinuousLinearMap.det := by
    change LinearMap.det (a.short⁻¹ • a.A.toLinearEquiv.toLinearMap) = _
    rw [LinearMap.det_smul, finrank_euclideanSpace_fin]
    rfl
  rw [hdet, abs_mul, abs_of_pos (pow_pos (inv_pos.mpr hs) _), inv_pow]
  field_simp

theorem weight_limit {x : ℕ → Test d} {y : Test d} (hy : y.U = ball d)
    (h : Limit x (ball d))
    (ht : Tendsto (fun j => normalized (x j)) atTop (𝓝 y.A.toContinuousLinearMap))
    (hk : Tendsto (fun j => (x j).freq) atTop (𝓝 y.k)) :
    Tendsto (fun j => (x j).weight) atTop (𝓝 y.weight) := by
  have hd : Tendsto (fun j => (normalized (x j)).det) atTop
      (𝓝 y.A.toContinuousLinearMap.det) := (ContinuousLinearMap.continuous_det.tendsto _).comp ht
  rw [weight_image y, hy]
  exact ((hd.abs.mul (volume_limit h)).mul (hk.pow d)).congr'
    (Eventually.of_forall fun j => (weight_normalized (x j)).symm)

end Stacks.Bounded
end
