-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.StretchStable
public import Stacks.BoundedVolume

@[expose] public section

noncomputable section
namespace Stacks.Bounded

open Drum Stacks.Stretch MeasureTheory Filter Set Topology
open Classical

variable {d : ℕ}

/-- For a limit with shortest axis one, pulling back a displacement
through the limit map does not increase its norm. -/
theorem inverse_bound (hd : 0 < d) {A : Stretch.Map d} (ha : axis A d = 1) (v : Euc d) :
    ‖A.symm v‖ ≤ ‖v‖ := by
  have h := lower_on_head A.toContinuousLinearMap ⟨d - 1, by omega⟩ (A.symm v) (by
    intro j hj
    change d - 1 < j.val at hj
    omega)
  change axis A d * ‖A.symm v‖ ≤ ‖A (A.symm v)‖ at h
  rwa [ha, one_mul, A.apply_symm_apply] at h

theorem pullback_bound (hd : 0 < d) {A : Stretch.Map d} (ha : axis A d = 1)
    (T : Op d) (v : Euc d) :
    ‖A.symm (T v)‖ ≤ (‖T - A.toContinuousLinearMap‖ + 1) * ‖v‖ := by
  have he : A.symm ((T - A.toContinuousLinearMap) v) + v = A.symm (T v) := by
    change A.symm (T v - A v) + v = _
    rw [map_sub, A.symm_apply_apply, sub_add_cancel]
  rw [← he, add_mul, one_mul]
  exact (norm_add_le _ _).trans (add_le_add_left
    ((inverse_bound hd ha _).trans ((T - A.toContinuousLinearMap).le_opNorm v)) _)

/-- The two factors account for operator norm error and input displacement. -/
def enlargement (A : Stretch.Map d) (a : Test d) (n : ℕ) : ℝ :=
  (‖normalized a - A.toContinuousLinearMap‖ + 1) * (1 + margin n)

theorem enlargement_limit {A : Stretch.Map d} {x : ℕ → Test d}
    (ht : Tendsto (fun j => normalized (x j)) atTop (𝓝 A.toContinuousLinearMap)) :
    Tendsto (fun j => enlargement A (x j) j) atTop (𝓝 1) := by
  have h := (((ht.sub_const A.toContinuousLinearMap).norm).add_const 1).mul
    (margin_zero.const_add 1)
  simpa only [enlargement, sub_self, norm_zero, zero_add, add_zero, one_mul] using h

theorem enclosure {A : Stretch.Map d} (ha : axis A d = 1)
    {a : Test d} {n : ℕ} (h : Near (ball d) a.U n) :
    a.D ⊆ dilateSet (a.short * enlargement A a n) (A '' ball d) := by
  rintro _ ⟨v, hv, rfl⟩
  have hn := Metric.mem_ball.mp ((near_balls h).2 hv)
  rw [dist_zero_right] at hn
  have hr : 0 < enlargement A a n := mul_pos (by positivity) (add_pos one_pos (margin_pos n))
  have hb : ‖A.symm (normalized a v)‖ < enlargement A a n :=
    (pullback_bound (by have := a.hd; omega) ha _ _).trans_lt
      (mul_lt_mul_of_pos_left hn (by positivity))
  refine ⟨(enlargement A a n)⁻¹ • A.symm (normalized a v), ?_, ?_⟩
  · rw [ball, Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr), inv_mul_lt_iff₀ hr, mul_one]
    exact hb
  · rw [map_smul, A.apply_symm_apply]
    change (enlargement A a n)⁻¹ • (a.short⁻¹ • a.A v) = _
    rw [smul_smul, mul_inv_rev]

/-- The bounded-axis geometric extraction for Corollary A8.1. -/
theorem boundedImages (d : ℕ) : Stretch.BoundedImages d := by
  intro hd x R k hu hr hm hk ht
  obtain ⟨A, φ, hφ, ha, hlim⟩ := normalized_subseq hr
  have hmid := middle_limit (x := x ∘ φ) hd hlim
    (fun δ hδ => hφ.tendsto_atTop.eventually (hm δ hδ))
  let y : Test d := ⟨by omega, ball d, (ball_smooth d).1, A, k, hk⟩
  obtain ⟨ψ, hψ, hnear⟩ := extraction_forall_of_eventually
    (P := fun n j => Near (ball d) (x (φ j)).U n) (hu.comp hφ).conv
  let σ := φ ∘ ψ
  have hs : StrictMono σ := hφ.comp hψ
  have hnorm : Tendsto (fun j => normalized (x (σ j))) atTop (𝓝 A.toContinuousLinearMap) :=
    hlim.comp hψ.tendsto_atTop
  refine ⟨y, σ, fun j => enlargement A (x (σ j)) j, rfl, ha, hmid, rfl, hs,
    enlargement_limit hnorm, ?_, Eventually.of_forall fun j => enclosure ha (hnear j)⟩
  exact weight_limit (y := y) rfl (hu.comp hs) hnorm (ht.comp hs.tendsto_atTop)
end Stacks.Bounded
end
