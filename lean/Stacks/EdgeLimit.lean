-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.EdgeSplit

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum
namespace Stacks.Edges.Interior

variable {d : ℕ} {X : ℕ → Interior d}

/-- At fixed distance from the wall the time of the short comparison
is fixed. The long time is chosen first and the discarded phase
volume may be chosen arbitrarily small after that. -/
def TwoTimes (X : ℕ → Interior d) :=
  ∃ (B : Band) (b C : ℝ), 0 < b ∧ 0 < C ∧ ∀ T : ℝ, 1+b < T →
    ∀ α : ℝ, 0 < α → Split X B T b C α

theorem two_times (hq : Tendsto (fun j => (X j).q) atTop atTop)
    (h : TwoTimes X) : Tendsto (fun j => (X j).value) atTop (𝓝 0) := by
  obtain ⟨B,b,C,hb,hc,H⟩ := h
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let M := 4 * B.weight d
  have hm : 0 ≤ M := mul_nonneg (by norm_num) (B.weight_nonneg _)
  let δ := (ε/4) / (M+1)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨T,hT⟩ := exists_gt (max (1+b) (C/δ))
  obtain ⟨hl,hr⟩ := max_lt_iff.mp hT
  have ht : 0 < T := by linarith
  have ha : 0 < b*δ := mul_pos hb hd
  have hs := split_bound hq hb ht hc ha (H T hl _ ha) (half_pos he)
  filter_upwards [hs] with j hj
  rw [Real.dist_eq,sub_zero]
  apply hj.trans_lt
  have hsmall : C/T ≤ δ := (div_le_iff₀ ht).mpr (by
    rw [mul_comm]; exact ((div_lt_iff₀ hd).mp hr).le)
  rw [mul_div_cancel_left₀ _ hb.ne']
  have hh : δ * (M+1) = ε/4 := div_mul_cancel₀ _ (by positivity : (M+1) ≠ 0)
  change M * _ + _ < _
  linarith only [hh,hd,mul_le_mul_of_nonneg_left hsmall hm]

end Stacks.Edges.Interior
