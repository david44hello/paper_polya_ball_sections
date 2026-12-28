-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PatchCover

@[expose] public noncomputable section

open Drum Set Metric Topology
open scoped ContDiff

namespace Stacks.Patch

/-! A single compact parameter set suffices at each fixed number of neighbors.
The order of the derivative can be arbitrarily high. -/

abbrev Params (d m : ℕ) := Fin m → Euc d × ℝ

variable {d m : ℕ}

def basic (d : ℕ) : ContDiffBump (0 : Euc d) := ⟨4, 9/2, by norm_num, by norm_num⟩

def total (p : Params d m) (y : Euc d) :=
  ∑ j, (basic d ((p j).1 + (p j).2 • y))^2

def regular (t : ℝ) := t + Net.correction t ^ 2

def profile (p : Params d m) (y : Euc d) := basic d y / Real.sqrt (regular (total p y))

theorem smooth_profile :
    ContDiff ℝ ∞ (fun z : Params d m × Euc d => profile z.1 z.2) := by
  have hw : ContDiff ℝ ∞ (fun z : Params d m × Euc d => total z.1 z.2) := by
    refine ContDiff.sum (fun j _ => ContDiff.pow (ContDiff.comp
      (f := fun z : Params d m × Euc d => (z.1 j).1 + (z.1 j).2 • z.2)
      (basic d).contDiff ?_) 2)
    fun_prop
  have he : ContDiff ℝ ∞ regular :=
    contDiff_id.add (Net.correction.contDiff.pow 2)
  have hp (p : Params d m) (y : Euc d) : 0 < regular (total p y) := by
    have ht : 0 ≤ total p y := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rcases ht.eq_or_lt with ht | ht
    · rw [← ht, regular, Net.correction.one_of_mem_closedBall
        (mem_closedBall_self Net.correction.rIn_pos.le)]
      norm_num
    · exact add_pos_of_pos_of_nonneg ht (sq_nonneg _)
  exact ((basic d).contDiff.comp contDiff_snd).fun_div
    ((he.comp hw).sqrt (fun z => (hp z.1 z.2).ne'))
    (fun z => (Real.sqrt_pos.mpr (hp z.1 z.2)).ne')

theorem profile_estimate (d m n : ℕ) :
    ∃ C : ℝ, ∀ p : Params d m, ‖p‖ ≤ 15 → ∀ y : Euc d, ‖y‖ ≤ 5 →
      ‖iteratedFDeriv ℝ n (profile p) y‖ ≤ C := by
  let B := fun z : Params d m × Euc d => profile z.1 z.2
  have hs : ContDiff ℝ ∞ B := smooth_profile
  have hc : Continuous (iteratedFDeriv ℝ n B) := hs.continuous_iteratedFDeriv (by simp)
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : Params d m × Euc d) 15).exists_bound_of_continuousOn
    hc.continuousOn
  let L := ContinuousLinearMap.inr ℝ (Params d m) (Euc d)
  refine ⟨C * ‖L‖^n, fun p hp y hy => ?_⟩
  let A := fun z => B ((p,0) + z)
  have ha : ContDiff ℝ ∞ A := hs.comp (contDiff_const.add contDiff_id)
  have h : profile p = A ∘ L := by
    ext z
    simp [A,B,L]
  rw [h,L.iteratedFDeriv_comp_right ha y (by simp)]
  refine ((iteratedFDeriv ℝ n A (L y)).norm_compContinuousLinearMap_le (fun _ => L)).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  unfold A
  rw [iteratedFDeriv_comp_add_left]
  apply hC
  simp [L, Prod.norm_def, hp, show ‖y‖ ≤ 15 by linarith]

theorem uniform_profile (d n M : ℕ) :
    ∃ C : ℝ, ∀ m ≤ M, ∀ p : Params d m, ‖p‖ ≤ 15 → ∀ y : Euc d, ‖y‖ ≤ 5 →
      ‖iteratedFDeriv ℝ n (profile p) y‖ ≤ C := by
  choose C h using fun m => profile_estimate d m n
  obtain ⟨R,hr⟩ := ((Set.finite_Iic M).image C).bddAbove
  exact ⟨R, fun m hm p hp y hy => (h m p hp y hy).trans (hr (mem_image_of_mem C hm))⟩

end Stacks.Patch
