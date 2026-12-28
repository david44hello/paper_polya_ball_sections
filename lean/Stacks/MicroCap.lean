-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.MicroLift

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Stretch Metric Stacks.Tubes
open scoped ContDiff RealInnerProductSpace
namespace Stacks.Micro
variable {d : ℕ} {D V : Set (Euc d)} {L : Euc d →L[ℝ] Euc d} {a : Euc d} {f : Euc d → ℝ}

def AdmitsCaps (D : Set (Euc d)) :=
  ∀ R : ℝ, ∃ E : Set (Euc d), Smooth E ∧ ∀ x : Euc d, ‖x‖ ≤ R → (x ∈ E ↔ x ∈ D)

theorem caps (hV : Smooth V) (hf : Defines V f)
    (hD : Defines D (fun x => f (a + L x))) (hn : D.Nonempty) :
    AdmitsCaps D := by
  intro R
  obtain ⟨x₀,h₀⟩ := hn
  obtain ⟨B,hB,hz⟩ := lift_bound hV.1.2.1 L a
  let r := max (max R B) ‖x₀‖
  have hr : B ≤ r := (le_max_right _ _).trans (le_max_left _ _)
  let F := fun x => f (a+L x)
  let g := fun x => F x - lid r x
  let E := {x | 0 < g x}
  have hg : ContDiff ℝ ∞ g := hD.1.sub (lid_smooth _)
  have ho : IsOpen E := isOpen_lt continuous_const hg.continuous
  have hi (x : Euc d) : x ∈ D ↔ 0 < F x := by rw [hD.2.1];rfl
  have he (x : Euc d) (hx : ‖x‖ ≤ r) : x ∈ E ↔ x ∈ D := by
    simp [E,g,(lid_zero hx).1,hi]
  have hs : E ⊆ D := fun x hx => (hi x).mpr ((lid_nn r x).trans_lt (sub_pos.mp hx))
  have ht (x : Euc d) (hx : x ∈ D) : a+L x ∈ V := by
    rw [hf.2.1]
    exact (hi x).mp hx
  obtain ⟨M,hM⟩ := hV.1.2.1.isCompact_closure.exists_bound_of_continuousOn hf.1.continuous.continuousOn
  have hb : Bornology.IsBounded E := by
    refine isBounded_closedBall.subset (show E ⊆ closedBall 0 (M+r^2+2) from ?_)
    intro x hx
    rw [mem_closedBall,dist_zero_right]
    have ha : F x ≤ M := (le_abs_self _).trans (hM _ (subset_closure (ht x (hs hx))))
    have hh : ramp (‖x‖^2-r^2) < F x := sub_pos.mp hx
    nlinarith [ramp_lower (‖x‖^2-r^2),sq_nonneg (‖x‖-1/2)]
  have hp : E.Nonempty := ⟨x₀,(he x₀ (le_max_right _ _)).mpr h₀⟩
  refine ⟨E,⟨⟨ho,hb,ho.measure_pos _ hp⟩,hb.isCompact_closure.of_isClosed_subset
    isClosed_frontier frontier_subset_closure,g,hg,rfl,?_⟩,
    fun x hx => he x (hx.trans ((le_max_left _ _).trans (le_max_left _ _)))⟩
  intro x hx hh
  have hmem : x ∈ closure D := closure_mono hs hx.1
  have h₁ : HasFDerivAt F ((fderiv ℝ f (a + L x)).comp L) x :=
    (hf.1.differentiable (by simp) _).hasFDerivAt.comp x (L.hasFDerivAt.const_add a)
  have h₂ := (lid_smooth r (d := d)).differentiable (by simp) x
  have hd : fderiv ℝ F x = fderiv ℝ (lid r) x := by
    rw [h₁.fderiv]
    exact sub_eq_zero.mp ((h₁.sub h₂.hasFDerivAt).fderiv.symm.trans hh)
  rcases le_or_gt ‖x‖ r with hx'|hx'
  · have hw : x ∈ frontier D :=
      ⟨hmem,fun hu => hx.2 (by rw [ho.interior_eq]; exact (he x hx').mpr (interior_subset hu))⟩
    exact hD.2.2 x hw (hd.trans (lid_zero hx').2)
  have hu : a + L x ∈ closure V :=
    (continuous_const.add L.continuous).closure_preimage_subset V (closure_mono
      (show D ⊆ (fun y => a + L y) ⁻¹' V from fun _ h => ht _ h) hmem)
  obtain ⟨z,hz',hz''⟩ := hz x hu
  have hh' := lid_out hx' (hz'.trans hr)
  rw [← hd,h₁.fderiv,ContinuousLinearMap.comp_apply,map_sub,hz'',sub_self,map_zero] at hh'
  exact lt_irrefl _ hh'

end Stacks.Micro
