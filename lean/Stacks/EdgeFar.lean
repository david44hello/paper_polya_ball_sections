-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.EdgeMoment

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

namespace Stacks.Edges
variable {k b A C δ : ℝ} {n : ℕ} {w : ℝ → ℝ}

/-- Near either edge the density can have a much smaller constant than
the global phase space bound. One additional moment absorbs the far part. -/
theorem local_surround (hk : 0 < k) (hb : 0 < b) (hl : 1 ≤ b*k)
    (ha : 0 < A) (hc : 0 ≤ C) (large : C ≤ A * (b * (δ*k)))
    (far : ∀ s, w s ≤ C * |s|^n)
    (near : ∀ s, abs (|s| - k) ≤ δ*k → w s ≤ A * k^n) :
    Surround w b k (A*k^n) (n+1) := by
  have h (s u : ℝ) (hu : |u| = |s|) :
      w s ≤ A * k^n * (1+|b*(u-k)|)^(n+1) := by
    by_cases hs : abs (|s| - k) ≤ δ*k
    · exact (near s hs).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀
        (le_add_of_nonneg_right (abs_nonneg _))))
    have hf : δ*k ≤ |u-k| := by
      have he := abs_abs_sub_abs_le_abs_sub u k
      rw [hu,abs_of_pos hk] at he
      exact (not_le.mp hs).le.trans he
    have h₀ : C ≤ A * (1+|b*(u-k)|) := by
      rw [abs_mul,abs_of_pos hb]
      exact large.trans (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hf hb.le).trans
        (le_add_of_nonneg_left zero_le_one)) ha.le)
    refine (far s).trans ?_
    rw [← hu]
    have hv := pow_le_pow_left₀ (abs_nonneg _) (dist_edge hk hb hl u) n
    refine (mul_le_mul h₀ hv (by positivity) (hc.trans h₀)).trans_eq ?_
    rw [mul_pow,pow_succ]
    ring
  intro s
  exact ⟨h s s rfl,h s (-s) (abs_neg s)⟩

theorem far_enough (hb : 0 < b) (ha : 0 < A) (hd : 0 < δ)
    {q : ℕ → ℝ} (hq : Tendsto q atTop atTop) (C : ℝ) :
    ∀ᶠ j in atTop, 0 < q j ∧ 1 ≤ b*q j ∧ C ≤ A*(b*(δ*q j)) := by
  have ht := ((hq.const_mul_atTop hd).const_mul_atTop hb).const_mul_atTop ha
  exact (hq.eventually_gt_atTop 0).and
    (((hq.const_mul_atTop hb).eventually (eventually_ge_atTop 1)).and
      (ht.eventually (eventually_ge_atTop C)))

end Stacks.Edges
