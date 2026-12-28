-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.ShortTransverse

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Metric
open scoped ContDiff
namespace Stacks.Short

variable {d : ℕ} {σ : ℝ}

def Controlled (η : ℕ → Euc d → ℝ) (s : Set (Euc d)) :=
  ∀ n : ℕ, ∃ C : ℝ, ∀ᶠ j in atTop, ∀ y ∈ s, ‖iteratedFDeriv ℝ n (η j) y‖ ≤ C

namespace Problem
variable {p : ℕ → Problem d σ}

theorem control_defining (hs : 0 < σ) (hl : 20*σ ≤ 1) (hu : Uniform p) :
    Controlled (fun j => (p j).defining) (closedBall 0 6) := by
  intro n
  obtain ⟨C,hC⟩ := hu.1 n
  exact ⟨C,hC.mono fun j hj y hy => (p j).power_bound hs hl n hj _ (by
    simpa only [mem_closedBall,dist_zero_right] using hy)⟩

theorem control_cutoff (hs : 0 < σ) (hu : Uniform p)
    {χ : Euc d → ℝ} (hc : ContDiff ℝ ∞ χ) :
    Controlled (fun j z => χ z * (p j).cutoff z) univ := by
  intro n
  choose C hC using hu.2
  have he : ∀ᶠ j in atTop, ∀ i ∈ Finset.range (n+1), ∀ y : Euc d, ‖y‖ ≤ 5 →
      ‖iteratedFDeriv ℝ (n-i) (p j).cutoff y‖ ≤ C (n-i) :=
    (eventually_all_finset _).mpr fun _ _ => hC _
  choose D hD using fun i : ℕ => (isCompact_closedBall (0 : Euc d) 5).exists_bound_of_continuousOn
    (hc.continuous_iteratedFDeriv (by simp : (i : WithTop ℕ∞) ≤ ∞)).continuousOn
  let F (i : ℕ) := (n.choose i : ℝ) * |D i| * |C (n-i)|
  refine ⟨∑ i ∈ Finset.range (n+1), F i,?_⟩
  filter_upwards [he] with j hj y _
  by_cases hy : ‖y‖ ≤ 5
  · refine (norm_iteratedFDeriv_mul_le hc (p j).cutoff_smooth y (by simp : (n : WithTop ℕ∞) ≤ ∞)).trans
      (Finset.sum_le_sum fun i hi => ?_)
    have hd := hD i y (by simpa only [mem_closedBall,dist_zero_right] using hy)
    unfold F
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hd.trans (le_abs_self _)) (Nat.cast_nonneg _))
      ((hj i hi y hy).trans (le_abs_self _)) (norm_nonneg _) (by positivity)
  have hz : y ∉ tsupport (iteratedFDeriv ℝ n (fun z => χ z * (p j).cutoff z)) := by
    intro h
    have hm := (p j).cutoff_support hs (tsupport_mul_subset_right (tsupport_iteratedFDeriv_subset n h))
    apply hy
    simpa only [mem_closedBall,dist_zero_right] using (ball_subset_closedBall hm)
  rw [image_eq_zero_of_notMem_tsupport hz,norm_zero]
  exact Finset.sum_nonneg fun i _ => by unfold F;positivity

end Problem
end Stacks.Short
