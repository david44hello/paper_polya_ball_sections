-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
namespace Stacks.Gamma

private theorem gamma_midpoint_sq (t : ℝ) (ht : 0 < t) :
    Real.Gamma (1+t) ^ 2 ≤
      Real.Gamma (t+1/2) * Real.Gamma (t+3/2) := by
  have h₁ : 0 < t + 1/2 := by linarith
  have h₂ : 0 < t + 3/2 := by linarith
  have hg₀ : 0 < Real.Gamma (1+t) := by
    apply Real.Gamma_pos_of_pos
    linarith
  have hg₁ : 0 < Real.Gamma (t+1/2) := by
    apply Real.Gamma_pos_of_pos
    exact h₁
  have hg₂ : 0 < Real.Gamma (t+3/2) := by
    apply Real.Gamma_pos_of_pos
    exact h₂
  have hc : ConvexOn ℝ (Set.Ioi (0 : ℝ))
      (fun x : ℝ => Real.log (Real.Gamma x)) :=
    Real.convexOn_log_Gamma
  have hlog := hc.2 h₁ h₂
    (show (0 : ℝ) ≤ 1/2 by norm_num)
    (show (0 : ℝ) ≤ 1/2 by norm_num)
    (show (1/2 : ℝ) + 1/2 = 1 by norm_num)
  simp only [smul_eq_mul] at hlog
  have hm :
      (1/2 : ℝ) * (t+1/2) + (1/2 : ℝ) * (t+3/2) = 1+t := by
    ring
  rw [hm] at hlog
  apply (Real.log_le_log_iff (pow_pos hg₀ 2) (mul_pos hg₁ hg₂)).mp
  rw [Real.log_pow, Real.log_mul (ne_of_gt hg₁) (ne_of_gt hg₂)]
  linarith

theorem gamma_ratios (t : ℝ) (ht : 0 < t) :
    let A := Real.Gamma (1+t) / Real.Gamma (t+1/2)
    let B := Real.Gamma (1+t) / Real.Gamma (t+3/2)
    A ^ 2 ≤ t+1/2 ∧ B ^ 2 * t ≤ 1 ∧ A * B ≤ 1 := by
  dsimp only
  have hc : 0 < t + 1/2 := by linarith
  have hd : 0 < t + 3/2 := by linarith
  have hg₁ : 0 < Real.Gamma (t+1/2) := by
    apply Real.Gamma_pos_of_pos
    exact hc
  have hg₂ : 0 < Real.Gamma (t+3/2) := by
    apply Real.Gamma_pos_of_pos
    exact hd
  have hrec :
      Real.Gamma (t+3/2) = (t+1/2) * Real.Gamma (t+1/2) := by
    have hr :
        Real.Gamma ((t+1/2)+1) = (t+1/2) * Real.Gamma (t+1/2) := by
      exact Real.Gamma_add_one (ne_of_gt hc)
    have he : (t+1/2)+1 = t+3/2 := by ring
    rw [he] at hr
    exact hr
  have hsq := gamma_midpoint_sq t ht
  have hsq' :
      Real.Gamma (1+t) ^ 2 ≤ (t+1/2) * Real.Gamma (t+1/2) ^ 2 := by
    calc
      Real.Gamma (1+t) ^ 2 ≤
          Real.Gamma (t+1/2) * Real.Gamma (t+3/2) := hsq
      _ = (t+1/2) * Real.Gamma (t+1/2) ^ 2 := by
        rw [hrec]
        ring
  have hA :
      (Real.Gamma (1+t) / Real.Gamma (t+1/2)) ^ 2 ≤ t+1/2 := by
    rw [div_pow]
    exact (div_le_iff₀ (pow_pos hg₁ 2)).2 hsq'
  have hBstrong :
      (Real.Gamma (1+t) / Real.Gamma (t+3/2)) ^ 2 * (t+1/2) ≤ 1 := by
    rw [div_pow, div_mul_eq_mul_div]
    apply (div_le_iff₀ (pow_pos hg₂ 2)).2
    calc
      Real.Gamma (1+t) ^ 2 * (t+1/2) ≤
          ((t+1/2) * Real.Gamma (t+1/2) ^ 2) * (t+1/2) :=
        mul_le_mul_of_nonneg_right hsq' (le_of_lt hc)
      _ = 1 * Real.Gamma (t+3/2) ^ 2 := by
        rw [hrec]
        ring
  have hB :
      (Real.Gamma (1+t) / Real.Gamma (t+3/2)) ^ 2 * t ≤ 1 := by
    calc
      (Real.Gamma (1+t) / Real.Gamma (t+3/2)) ^ 2 * t ≤
          (Real.Gamma (1+t) / Real.Gamma (t+3/2)) ^ 2 * (t+1/2) :=
        mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
      _ ≤ 1 := hBstrong
  have hAB :
      (Real.Gamma (1+t) / Real.Gamma (t+1/2)) *
        (Real.Gamma (1+t) / Real.Gamma (t+3/2)) ≤ 1 := by
    rw [div_mul_div_comm]
    apply (div_le_iff₀ (mul_pos hg₁ hg₂)).2
    simpa only [pow_two, one_mul] using hsq
  exact ⟨hA, hB, hAB⟩

end Stacks.Gamma
end
