-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.SmoothWeight

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Edges Stacks.Packets
namespace Stacks.Edges.Band

variable {d : ℕ} {b C : ℝ} {μ : ℕ → Measure ℝ} {Q V : ℕ → ℝ}
    (B : Band)

def EdgeLimit (d : ℕ) (μ : ℕ → Measure ℝ) (Q V : ℕ → ℝ) (f : ℝ → ℝ) :=
  Tendsto (fun j => (∫ s, edges f (Q j) s ∂μ j) / Q j^(d-1) -
    V j * coefficient d f) atTop (𝓝 0)

/-- An edge limit for every fixed time makes the difference between
the closed count and a fixed short-time smooth count lower order.
The first profile has zero integral. The second costs O(1/T). -/
theorem close (hq : Tendsto Q atTop atTop) (hb : 0 < b)
    (hv : ∀ᶠ j in atTop, |V j| ≤ C)
    (hi : ∀ T : ℝ, b ≤ T → ∀ᶠ j in atTop, B.K.Valid T (Q j) (μ j))
    (hm : ∀ T : ℝ, b ≤ T → EdgeLimit d μ Q V (B.tailProfile b T) ∧
      EdgeLimit d μ Q V (B.guardProfile T)) :
    Tendsto (fun j => ((μ j).real (Icc (-(Q j)) (Q j)) -
      (∫ s, B.K.smooth b (Q j) s ∂μ j)) / Q j^(d-1)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have hp := (B.guard_small d).abs.const_mul C
  rw [abs_zero,mul_zero] at hp
  have hε : 0 < ε/3 := by positivity
  obtain ⟨T,ht,hw⟩ := ((eventually_ge_atTop b).and (hp.eventually_lt_const hε)).exists
  obtain ⟨h₁,h₂⟩ := hm T ht
  unfold EdgeLimit at h₁ h₂
  simp only [B.tail_coeff,mul_zero,sub_zero] at h₁
  filter_upwards [hq.eventually_gt_atTop 0,hi b le_rfl,hi T ht,hv,
    Metric.tendsto_nhds.mp h₁ _ hε,Metric.tendsto_nhds.mp h₂ _ hε] with j hj h₃ h₄ h₅ hu hz
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos (pow_pos hj _)] at hu ⊢
  rw [Real.dist_eq,sub_zero] at hz
  have hm := div_le_div_of_nonneg_right (B.cost_smooth hj (hb.trans_le ht) h₃.1 h₄)
    (pow_pos hj (d-1)).le
  rw [add_div] at hm
  have hle := (le_abs_self (V j * coefficient d (B.guardProfile T))).trans_lt (by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right h₅ (abs_nonneg _)).trans_lt hw)
  exact hm.trans_lt (by linarith only [hu,(abs_lt.mp hz).2,hle])

end Stacks.Edges.Band
