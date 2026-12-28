-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.WallInput
public import Stacks.PolyWindows

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Stacks.WallCos Stacks.Edges
open scoped ContDiff

namespace Stacks.Polytope
variable {d M : ℕ} {P : ℕ → Body (d+1) M} {k : ℕ → ℝ}

namespace Sequence
variable (S : Sequence P k)

theorem apply_local (h : FlatPropagation d)
    (profiles : ∃ C : ℝ, 0 ≤ C ∧ ∀ j i, ∀ A : (S.Q j).Window i,
      ContDiff ℝ ∞ A.W ∧ HasCompactSupport A.W ∧ cost A.W ≤ C) : S.Flat := by
  obtain ⟨T,hT,ht⟩ := h
  obtain ⟨B⟩ := Edges.nonempty_band
  let b := T / B.R
  have hb : 0 < b := div_pos hT B.pos
  have htime : B.R * b = T := mul_div_cancel₀ _ B.pos.ne'
  obtain ⟨C,hc,hW⟩ := profiles
  let V := 5^(d+1) * unitBallVol (d+1)
  let D := price B (d+1) b * (2 * V / (2*Real.pi)^(d+1)) + penalty d * C * b
  let L := max 1 (1 / b)
  let σ := shrinkFactor S.R
  have hs : 0 < σ := (factor_bounds S.large).1
  let J := LocalCount.cost (d+1) (L/σ) (M * unitBallVol d)
  refine ⟨max 1 (max D J),zero_lt_one.trans_le (le_max_left _ _),.of_forall fun j i h => ?_⟩
  let Q := S.Q j
  have hk := Q.H.k_pos
  have hr := Q.radius_pos i
  have hg := Q.patches.positive i
  change |Q.patches.error i / (k j * Q.patches.g i)^(d+1-1)| ≤ _
  apply le_trans _ (le_max_right _ _)
  by_cases hl : k j * Q.radius i ≤ L
  · have hx : k j * Q.patches.g i ≤ L/σ := by
      rw [le_div_iff₀ hs,mul_assoc,mul_comm (Q.patches.g i)]
      exact hl
    exact (Q.small_error i hx).trans (le_max_right _ _)
  have h₁ := (le_max_right 1 (1/b)).trans (le_of_not_ge hl)
  have h₂ : 1 ≤ b*(k j * Q.radius i) := by
    rw [mul_comm]
    exact (div_le_iff₀ hb).mp h₁
  obtain ⟨l,hf⟩ := h
  obtain ⟨A⟩ := Q.window i (l := l) hf
  have hm : A.Matched (B.R*b) := by rw [htime];exact ht Q i A
  have hw : ContDiff ℝ ∞ A.W ∧ HasCompactSupport A.W ∧ cost A.W ≤ C :=
    hW j i A
  have hat := A.local_estimate B hb h₂ hw.1 hw.2.1 hm
  have hcost : penalty d * cost A.W / (k j * Q.radius i) ≤ penalty d * C * b := by
    rw [div_le_iff₀ (mul_pos hk hr),mul_assoc]
    exact (mul_le_mul_of_nonneg_left hw.2.2 (penalty_nonneg d)).trans
      (le_mul_of_one_le_right (mul_nonneg (penalty_nonneg _) hc) h₂)
  have h₃ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left A.volume_bound (by norm_num : (0:ℝ)≤2))
    (by positivity : 0 ≤ (2*Real.pi)^(d+1))) (price_nonneg B (d+1) hb)
  have hV : 0 ≤ V := mul_nonneg (by positivity) ENNReal.toReal_nonneg
  have hn : 0 ≤ D := add_nonneg (mul_nonneg (price_nonneg B _ hb) (by positivity))
    (mul_nonneg (mul_nonneg (penalty_nonneg _) hc) hb.le)
  have hu : Q.radius i ≤ Q.patches.g i := by
    rw [Q.radius_eq]
    exact mul_le_of_le_one_left hg.le (by linarith [(factor_bounds S.large).2.1])
  apply le_trans _ (le_max_left _ _)
  rw [Nat.add_sub_cancel,abs_div,abs_of_pos (pow_pos (mul_pos hk hg) _),
    div_le_iff₀ (pow_pos (mul_pos hk hg) _)]
  exact hat.trans ((mul_le_mul_of_nonneg_right (add_le_add h₃ hcost)
    (pow_pos (mul_pos hk hr) _).le).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_pos hk hr).le (mul_le_mul_of_nonneg_left hu hk.le) _) hn))

end Sequence
end Stacks.Polytope
