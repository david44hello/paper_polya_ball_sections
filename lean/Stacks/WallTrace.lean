-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.WallModel
public import Stacks.WallSlice
public import Stacks.EdgeRadial

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Slabs Stacks.Edges
open scoped ContDiff

namespace Stacks.WallCos
variable {d : ℕ} {k V b : ℝ} {W : ℝ → ℝ}

theorem reflection (hd : 1 ≤ d) (F : Chart d) (hk : 0 < k) (V : ℝ)
    (hw : ContDiff ℝ ∞ W) (hs : HasCompactSupport W) :
    |(∫ ξ in Metric.closedBall (0 : Euc (d+1)) k, weight F V W ξ) -
        Stretch.c (d+1) * k^(d+1) * V + Stretch.c d / 4 * k^d * W 0| ≤
      penalty d * cost W / k * k^d := by
  have hh : Continuous (height F) :=
    ((WithLp.prod_continuous_ofLp 2 (Euc d) ℝ).comp F.symm.continuous).snd
  let U := Metric.closedBall (0 : Euc (d+1)) k
  have hc := continuous_transform hw.continuous hs
  have hi : IntegrableOn (fun ξ => transform W (height F ξ) / (2*π)^(d+1)) U :=
    ((hc.comp hh).div_const _).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hj : IntegrableOn (fun _ => V / (2*π)^(d+1)) U :=
    integrableOn_const Metric.isBounded_closedBall.measure_lt_top.ne
  simp only [weight,sub_div]
  rw [integral_sub hj hi,phase _ hk,integral_div,slice hd F hk hc]
  let t := ∫ u in Icc (-k) k, cut d k u * transform W u
  let A := unitBallVol d * k^d / (2*π)^(d+1)
  have ha : 0 ≤ A := div_nonneg (mul_nonneg ENNReal.toReal_nonneg (pow_pos hk _).le) (by positivity)
  have eq : Stretch.c (d+1)*k^(d+1)*V - unitBallVol d*k^d*t/(2*π)^(d+1) -
      Stretch.c (d+1)*k^(d+1)*V + Stretch.c d/4*k^d*W 0 = A * (π/2*W 0 - t) := by
    unfold A Stretch.c
    rw [pow_succ (2*π)]
    field_simp
    ring
  change |Stretch.c (d+1)*k^(d+1)*V - unitBallVol d*k^d*t/(2*π)^(d+1) -
      Stretch.c (d+1)*k^(d+1)*V + Stretch.c d/4*k^d*W 0| ≤ _
  rw [eq,abs_mul,abs_of_nonneg ha]
  refine (mul_le_mul_of_nonneg_left (weighted d hk hw hs) ha).trans_eq ?_
  unfold penalty A
  ring

theorem half_space (B : Band) (hd : 1 ≤ d) (F : Chart d) (hk : 0 < k) (hb : 0 < b)
    (hl : 1 ≤ b*k) (hw : ContDiff ℝ ∞ W) (hs : HasCompactSupport W) (hp : ∀ t, 0 ≤ W t)
    (hv : (∫ t in Ioi (0 : ℝ), W t) = V) {μ : Measure ℝ}
    (ha : Agree μ (weight F V W) (B.R*b)) :
    |μ.real (Icc (-k) k) - Stretch.c (d+1) * k^(d+1) * V + Stretch.c d / 4 * k^d * W 0| ≤
      (price B (d+1) b * (2*V/(2*π)^(d+1)) + penalty d * cost W / k) * k^d := by
  have h := sharp B (by omega) hk hb hl ha (weight_continuous F V hw.continuous hs)
    (weight_bound F hw.continuous hs hp hv)
  rw [Nat.add_sub_cancel] at h
  have h' := reflection hd F hk V hw hs
  rw [add_mul]
  exact abs_le.mpr (by constructor <;> linarith only [abs_le.mp h,abs_le.mp h'])

end Stacks.WallCos
