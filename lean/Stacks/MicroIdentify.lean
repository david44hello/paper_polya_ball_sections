-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.MicroAxis
public import Stacks.MicroInverse
public import Stacks.MicroMatch

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Short Stacks.Jets Metric
open scoped ContDiff RealInnerProductSpace
namespace Stacks.Micro
variable {d : ℕ} {D K : Set (Euc d)} {U : ℕ → Set (Euc d)}

/-- On a given bounded window, use one ambient change of variables.
Both it and its inverse converge uniformly in every derivative. -/
structure Identifies (U : ℕ → Set (Euc d)) (E : Set (Euc d)) (r : ℝ) where
  e : ℕ → Euc d ≃ₜ Euc d
  smooth : ∀ j, ContDiff ℝ ∞ (e j) ∧ ContDiff ℝ ∞ (e j).symm
  forward : Close (fun j => e j)
  backward : Close (fun j => (e j).symm)
  covers : ∀ᶠ j in atTop, ∀ x : Euc d, ‖x‖ ≤ r → ((e j) x ∈ U j ↔ x ∈ E)

theorem identify (H : LocalWalls U D) {E : Set (Euc d)} {r : ℝ}
    {L : Set (Euc d)} (hl : IsCompact L) (hi : L ⊆ D)
    (he : ∀ x : Euc d, ‖x‖ ≤ r → (x ∈ E ↔ x ∈ D)) : ∃ A : Identifies U E r,
      ∀ᶠ j in atTop, ∀ x ∈ L, A.e j x = x := by
  obtain ⟨F,hf,hc,heq,hm⟩ := slide_matches H (isCompact_closedBall (0:Euc d) (r+1)) hl hi
  obtain ⟨e,hs,hF,hb⟩ := inverse_motion F hf hc
  have ha : Close (fun j => e j) := by
    intro n ε hε
    filter_upwards [hF,hc n ε hε] with j hj hg x
    simp only [hj];exact hg x
  have hb' : Close (fun j => (e j).symm) := hb
  refine ⟨⟨fun j => (e j).symm,fun j => ⟨(hs j).2,(hs j).1⟩,hb',ha,?_⟩,?_⟩
  case refine_2 =>
    filter_upwards [hF] with j hj x hx
    change (e j).symm x = x
    exact (e j).symm_apply_eq.mpr ((hj x).trans (heq j x hx)).symm
  filter_upwards [hm,hF,hb'.displacement zero_lt_one] with j hj hf hd x hx
  have hm' : (e j).symm x ∈ closedBall (0 : Euc d) (r+1) := by
    rw [mem_closedBall,dist_zero_right]
    have hh : dist ((e j).symm x) x ≤ 1 := hd x
    linarith [norm_sub_norm_le ((e j).symm x) x,dist_eq_norm ((e j).symm x) x]
  have hh := hj _ hm'
  rw [← hf,Homeomorph.apply_symm_apply] at hh
  exact hh.symm.trans (he x hx).symm

end Stacks.Micro
