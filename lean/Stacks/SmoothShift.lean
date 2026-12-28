-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.SmoothCluster

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Packets
namespace Stacks.Edges.Band
variable (B : Band) {b T q : ℝ}

def rise (s x : ℝ) := B.K.tail (x-s) - B.K.tail x

theorem rise_reverse (s x : ℝ) : B.rise (-s) x = -B.rise s (-x) := by
  rw [rise,rise,show -x-s = -(x- -s) by ring,B.tail_reverse,B.tail_reverse]
  ring

theorem rise_mass (s : ℝ) : (∫ x, B.rise (-s) x) = -(∫ x, B.rise s x) := by
  simp_rw [B.rise_reverse,integral_neg,integral_neg_eq_self]

theorem rise_bound (s x : ℝ) : |B.rise s x| ≤ 1 := by
  rw [rise,abs_le]
  constructor <;> linarith [B.K.lower x,B.K.upper x,B.K.lower (x-s),B.K.upper (x-s)]

theorem guard_between {y z : ℝ} (hy : 0 < y) (h : y ≤ z) :
    B.K.guard z ≤ B.K.guard y := by
  simpa [guardProfile] using B.guard_smaller hy h 1

theorem guard_negative {x y : ℝ} (hy : y < 0) (h : x ≤ y) :
    B.K.guard x ≤ B.K.guard y := by
  simpa only [mul_neg,mul_one,neg_neg] using
    B.guard_smaller (neg_pos.mpr hy) (neg_le_neg h) (-1)

theorem rise_far {s x : ℝ} (hs : 2*|s| < |x|) (hb : 0 < b) (hl : b ≤ 1/2) :
    |B.rise s x| ≤ 2 * B.guardProfile b x := by
  have h₁ := B.K.step_bound (x-s)
  have h₂ := B.K.step_bound x
  rw [rise,guardProfile,two_mul]
  refine (abs_sub_le _ (Kernel.step x) _).trans (add_le_add ?_ ?_)
  · rw [abs_sub_comm]
    rcases lt_or_gt_of_ne (show x ≠ 0 from fun h => by
      rw [h,abs_zero] at hs;linarith [abs_nonneg s]) with hx|hx
    · have ht : x-s ≤ b*x := by
        rw [abs_of_neg hx] at hs
        nlinarith [neg_le_abs s]
      have hy := mul_neg_of_pos_of_neg hb hx
      rw [show Kernel.step x = Kernel.step (x-s) by
        simp [Kernel.step,hx.le,ht.trans hy.le]]
      exact h₁.trans (B.guard_negative hy ht)
    have ht : b*x ≤ x-s := by
      rw [abs_of_pos hx] at hs
      nlinarith [le_abs_self s]
    have hy := mul_pos hb hx
    rw [show Kernel.step x = Kernel.step (x-s) by
      simp [Kernel.step,hx.not_ge,(hy.trans_le ht).not_ge]]
    exact h₁.trans (B.guard_between hy ht)
  exact h₂.trans (by simpa only [one_mul] using B.guard_smaller hb (by linarith : b ≤ 1) x)

theorem rise_guard (s : ℝ) {A : ℝ} (ha : 0 < A) :
    ∃ b : ℝ, 0 < b ∧ 2*π*(B.R*b) < A ∧
      ∀ x, |B.rise s x| ≤ 2 * B.guardProfile b x := by
  have hz : B.K.guard 0 = 1 := div_self B.K.pos.ne'
  have ht := (B.guard_cont.tendsto 0).eventually_const_lt (by rw [hz];norm_num : 1/2 < B.K.guard 0)
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp ht
  have hp := B.pos
  let b := min (min (1/2) (A/(4*π*B.R))) (δ/(2*|s|+1))
  have hb : 0 < b := by unfold b;positivity
  have hl : b ≤ 1/2 ∧ b ≤ A/(4*π*B.R) := le_min_iff.mp (min_le_left _ _)
  have hu : b ≤ δ/(2*|s|+1) := min_le_right _ _
  refine ⟨b,hb,by linarith [(le_div_iff₀ (by positivity : 0 < 4*π*B.R)).mp hl.2],fun x => ?_⟩
  rcases lt_or_ge (2*|s|) |x| with hx|hx
  · exact B.rise_far hx hb hl.1
  have hm : b*x ∈ Metric.ball (0:ℝ) δ := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_mul,abs_of_pos hb]
    exact (mul_lt_mul_of_pos_left (by linarith : |x| < 2*|s|+1) hb).trans_le
      ((le_div_iff₀ (by positivity : 0 < 2*|s|+1)).mp hu)
  have hg : 1/2 < B.K.guard (b*x) := hd hm
  unfold guardProfile
  linarith [B.rise_bound s x]

end Stacks.Edges.Band
