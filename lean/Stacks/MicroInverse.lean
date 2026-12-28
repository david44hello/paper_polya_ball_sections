-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.JetLimit
public import Drum.Analysis

@[expose] public noncomputable section

open Drum Set MeasureTheory Filter Topology
open scoped ContDiff

namespace Stacks.Micro

open Jets

private theorem eventually_all_points {E : Type} [Nonempty E] {P : ℕ → E → Prop}
    (h : ∀ z : ℕ → E, ∀ᶠ j in atTop, P j (z j)) :
    ∀ᶠ j in atTop, ∀ x, P j x := by
  classical
  let z (j : ℕ) := Classical.epsilon (fun x => ¬ P j x)
  filter_upwards [h z] with j hj
  by_contra h'
  exact (Classical.epsilon_spec (not_forall.mp h')) hj

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def Small (g : E → E) : Prop :=
  ∀ x, ‖iteratedFDeriv ℝ 1 (g - id) x‖ ≤ 1 / 2

private def ApproachesId (g : ℕ → E → E) : Prop :=
  ∀ n : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ x : E,
    ‖iteratedFDeriv ℝ n (g j - id) x‖ ≤ ε

private theorem Small.deriv {g : E → E} (h : Small g) (hs : ContDiff ℝ ∞ g) (x : E) :
    ‖fderiv ℝ g x - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2 := by
  have hx := h x
  change ‖iteratedFDeriv ℝ 1 (fun z => g z - id z) x‖ ≤ _ at hx
  rwa [norm_iteratedFDeriv_one, fderiv_fun_sub (hs.differentiable (by simp) x)
    differentiableAt_id, fderiv_id] at hx

private theorem ApproachesId.through {g : ℕ → E → E} (hc : ApproachesId g)
    (hs : ∀ j, ContDiff ℝ ∞ (g j)) {w : ℕ → E} (hw : Tendsto w atTop (𝓝 0)) (k : ℕ) :
    Through k w 0 g id := by
  intro i _
  have h : Tendsto (fun j => iteratedFDeriv ℝ i (g j) (w j) -
      iteratedFDeriv ℝ i id (w j)) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [hc i (ε / 2) (half_pos hε)] with j hj
    have hb := hj (w j)
    rw [iteratedFDeriv_sub ((hs j).of_le (by simp)) contDiff_id] at hb
    rw [dist_zero_right]
    exact hb.trans_lt (half_lt_self hε)
  simpa only [zero_add, sub_add_cancel] using h.add (Through.fixed hw contDiff_id i le_rfl)

/-- Conjugating by translation moves the evaluation point to zero. -/
private def centered (a : E) (e : E ≃ₜ E) : E ≃ₜ E :=
  (Homeomorph.addLeft a).trans (e.trans (Homeomorph.addLeft a).symm)

private theorem centered_smooth (a : E) {e : E ≃ₜ E} (hs : ContDiff ℝ ∞ e) :
    ContDiff ℝ ∞ (centered a e) := by
  change ContDiff ℝ ∞ (fun x => -a + e (a + x))
  exact contDiff_const.add (hs.comp (contDiff_const.add contDiff_id))

private theorem centered_jet (a : E) (e : E ≃ₜ E) (n : ℕ) (x : E) :
    iteratedFDeriv ℝ n (⇑(centered a e) - id) x =
      iteratedFDeriv ℝ n (⇑e - id) (a + x) := by
  have he : ⇑(centered a e) - id = fun y => (⇑e - id : E → E) (a + y) := by
    funext y
    change -a + e (a + y) - y = e (a + y) - (a + y)
    abel
  rw [he, iteratedFDeriv_comp_add_left]

variable [CompleteSpace E]

/-- The global mean value bound gives the hypotheses for the global inverse
theorem, also on the zero-dimensional space. -/
private theorem small_homeomorph {g : E → E} (hs : ContDiff ℝ ∞ g) (h : Small g) :
    ∃ e : E ≃ₜ E, ⇑e = g := by
  let I := ContinuousLinearEquiv.refl ℝ E
  have ha : ApproximatesLinearOn g (I : E →L[ℝ] E) univ (1 / 2) := by
    intro x hx y hy
    simpa [I] using convex_univ.norm_image_sub_le_of_norm_fderiv_le'
      (fun u _ => hs.differentiable (by simp) u) (fun u _ => h.deriv hs u) hy hx
  have hc : Subsingleton E ∨ (1 / 2 : NNReal) < ‖(I.symm : E →L[ℝ] E)‖₊⁻¹ := by
    rcases subsingleton_or_nontrivial E with hE | hE
    · exact Or.inl hE
    · right
      change (1 / 2 : NNReal) < ‖ContinuousLinearMap.id ℝ E‖₊⁻¹
      norm_num
  exact ⟨ha.toHomeomorph g hc, rfl⟩

/-- Invert the derivative by the Neumann series. The inverse function theorem
then identifies this inverse with the derivative of the global inverse. -/
private theorem inverse_data (e : E ≃ₜ E) (hs : ContDiff ℝ ∞ e) (h : Small e) :
    ContDiff ℝ ∞ e.symm ∧
    (∀ y, ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (fderiv ℝ e (e.symm y))) ∧
    ContinuousLinearMap.inverse ∘ (fderiv ℝ e ∘ e.symm) = fderiv ℝ e.symm := by
  have H (y : E) : ContDiffAt ℝ ∞ e.symm y ∧
      ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (fderiv ℝ e (e.symm y)) ∧
      ContinuousLinearMap.inverse (fderiv ℝ e (e.symm y)) = fderiv ℝ e.symm y := by
    let A := fderiv ℝ e (e.symm y)
    have hA : ‖1 - A‖ < 1 := by
      rw [norm_sub_rev]
      exact (h.deriv hs _).trans_lt (by norm_num)
    let L := ContinuousLinearEquiv.ofUnit (Units.oneSub (1 - A) hA)
    have hL : (L : E →L[ℝ] E) = A := by
      change 1 - (1 - A) = A
      rw [sub_sub_cancel]
    have hd : HasFDerivAt e (L : E →L[ℝ] E) (e.symm y) := by
      rw [hL]
      exact (hs.differentiable (by simp) _).hasFDerivAt
    refine ⟨e.toOpenPartialHomeomorph.contDiffAt_symm (mem_univ _) hd hs.contDiffAt, ?_⟩
    change ContDiffAt ℝ ∞ ContinuousLinearMap.inverse A ∧
      ContinuousLinearMap.inverse A = fderiv ℝ e.symm y
    rw [← hL, ContinuousLinearMap.inverse_equiv]
    exact ⟨contDiffAt_map_inverse L,
      (e.toOpenPartialHomeomorph.hasFDerivAt_symm (mem_univ _) hd).fderiv.symm⟩
  exact ⟨contDiff_iff_contDiffAt.mpr fun y => (H y).1, fun y => (H y).2.1,
    funext fun y => (H y).2.2⟩

/-- The chain rule reduces order k+1 of the inverse to order k of the inverse
and order k of the forward derivative evaluated along the inverse. -/
private theorem inverse_through (e : ℕ → E ≃ₜ E) (hs : ∀ j, ContDiff ℝ ∞ (e j))
    (hb : ∀ j, Small (e j)) (hc : ApproachesId (fun j => e j)) (k : ℕ) :
    Through k (fun _ => 0) 0 (fun j => (e j).symm) id := by
  have hw : Tendsto (fun j => (e j).symm 0) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [hc 0 (ε / 2) (half_pos hε)] with j hj
    have h := hj ((e j).symm 0)
    rw [norm_iteratedFDeriv_zero, Pi.sub_apply, id_eq, Homeomorph.apply_symm_apply,
      zero_sub, norm_neg] at h
    rw [dist_zero_right]
    exact h.trans_lt (half_lt_self hε)
  have hD (j : ℕ) := inverse_data (e j) (hs j) (hb j)
  induction k with
  | zero => exact Through.zero_iff.mpr hw
  | succ k ih =>
    refine Through.succ_iff.mpr ⟨hw, ?_⟩
    have hA := (hc.through hs hw (k + 1)).deriv.comp ih
      (fun j => (hD j).1) contDiff_id
      (fun j _ => ((hs j).fderiv_right (by simp)).contDiffAt)
      (fun _ => ((contDiff_id (n := ∞)).fderiv_right (by simp)).contDiffAt)
    have hI : fderiv ℝ (id : E → E) = (fun _ => ContinuousLinearMap.id ℝ E) :=
      funext fun _ => fderiv_id
    rw [Function.comp_id, hI] at hA
    have hInv := Through.fixedAt (k := k) hA.value
      (contDiffAt_map_inverse (ContinuousLinearEquiv.refl ℝ E))
    have h := hInv.comp hA
      (fun j => ((hs j).fderiv_right (by simp)).comp (hD j).1) contDiff_const
      (fun j p => (hD j).2.1 p)
      (fun _ => contDiffAt_map_inverse (ContinuousLinearEquiv.refl ℝ E))
    have he (j : ℕ) := (hD j).2.2
    simp only [he] at h
    simpa only [Function.comp_def, ContinuousLinearMap.inverse_id, hI] using h

/-- The centers may vary arbitrarily, so convergence at the recentered origin
controls all evaluation points simultaneously. -/
private theorem inverse_uniform (e : ℕ → E ≃ₜ E) (hs : ∀ j, ContDiff ℝ ∞ (e j))
    (hb : ∀ j, Small (e j)) (hc : ApproachesId (fun j => e j)) :
    ApproachesId (fun j => (e j).symm) := by
  intro n ε hε
  apply eventually_all_points
  intro z
  let g (j : ℕ) := centered (z j) (e j)
  have gs (j : ℕ) : ContDiff ℝ ∞ (g j) := centered_smooth _ (hs j)
  have gb (j : ℕ) : Small (g j) := by
    intro x
    unfold g
    rw [centered_jet]
    exact hb j _
  have gc : ApproachesId (fun j => g j) := by
    intro i δ hδ
    filter_upwards [hc i δ hδ] with j hj x
    unfold g
    rw [centered_jet]
    exact hj _
  have h := inverse_through g gs gb gc n n le_rfl
  filter_upwards [Metric.tendsto_nhds.mp h ε hε] with j hj
  have he := centered_jet (z j) (e j).symm n 0
  rw [add_zero] at he
  rw [← he]
  change ‖iteratedFDeriv ℝ n (⇑(g j).symm - id) 0‖ ≤ ε
  rw [iteratedFDeriv_sub ((inverse_data (g j) (gs j) (gb j)).1.of_le (by simp)) contDiff_id]
  rw [dist_eq_norm] at hj
  exact hj.le

end

/-- Smooth maps approaching the identity uniformly in every derivative are
eventually diffeomorphisms, whose inverses have the same convergence. -/
theorem inverse_motion {d : ℕ} (f : ℕ → Euc d → Euc d)
    (hs : ∀ j, ContDiff ℝ ∞ (f j))
    (hc : ∀ n : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ x : Euc d,
      ‖iteratedFDeriv ℝ n (fun z => f j z - z) x‖ ≤ ε) :
    ∃ e : ℕ → Euc d ≃ₜ Euc d, (∀ j, ContDiff ℝ ∞ (e j) ∧ ContDiff ℝ ∞ (e j).symm) ∧
      (∀ᶠ j in atTop, ∀ x, (e j) x = f j x) ∧
      ∀ n : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ x : Euc d,
        ‖iteratedFDeriv ℝ n (fun z => (e j).symm z - z) x‖ ≤ ε := by
  classical
  have H (j : ℕ) : ∃ e : Euc d ≃ₜ Euc d,
      ContDiff ℝ ∞ e ∧ Small e ∧ (Small (f j) → ⇑e = f j) := by
    by_cases h : Small (f j)
    · obtain ⟨e, he⟩ := small_homeomorph (hs j) h
      exact ⟨e, he.symm ▸ hs j, he.symm ▸ h, fun _ => he⟩
    · refine ⟨Homeomorph.refl _, contDiff_id, ?_, fun h' => (h h').elim⟩
      change Small (id : Euc d → Euc d)
      intro x
      rw [iteratedFDeriv_sub contDiff_id contDiff_id, sub_self]
      simp
  choose e es eb ef using H
  have he : ∀ᶠ j in atTop, ⇑(e j) = f j := by
    filter_upwards [hc 1 (1 / 2) (by norm_num)] with j hj
    exact ef j hj
  refine ⟨e, fun j => ⟨es j, (inverse_data (e j) (es j) (eb j)).1⟩,
    he.mono fun _ hj x => congrFun hj x, inverse_uniform e es eb ?_⟩
  intro n ε hε
  filter_upwards [he, hc n ε hε] with j hj hb
  rw [hj]
  exact hb

end Stacks.Micro
