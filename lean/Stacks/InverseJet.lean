-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.Core
public import Drum.Analysis

@[expose] public noncomputable section
open Drum MeasureTheory Set Filter Topology
open scoped ContDiff

namespace Stacks.Short

/-- A local composition estimate with a single bound for every order up to `n`. -/
private theorem jet_comp_bound {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : F → G} {f : E → F} {x : E} {n : ℕ} {A B : ℝ}
    (hg : ContDiffAt ℝ ∞ g (f x)) (hf : ContDiffAt ℝ ∞ f x)
    (hA : ∀ i : ℕ, i ≤ n → ‖iteratedFDeriv ℝ i g (f x)‖ ≤ A)
    (hB : ∀ i : ℕ, i ≤ n → ‖iteratedFDeriv ℝ i f x‖ ≤ B) :
    ∀ i : ℕ, i ≤ n → ‖iteratedFDeriv ℝ i (g ∘ f) x‖ ≤ n.factorial * A * (max B 1) ^ n := by
  obtain ⟨s, hs, hfs⟩ := hf.contDiffOn (m := n) (by simp) (by simp)
  obtain ⟨t, ht, hgt⟩ := hg.contDiffOn (m := n) (by simp) (by simp)
  let u := interior (s ∩ f ⁻¹' interior t)
  have hu : IsOpen u := isOpen_interior
  have hx : x ∈ u := mem_interior_iff_mem_nhds.mpr (inter_mem hs
    (hf.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds
      (mem_interior_iff_mem_nhds.mpr ht))))
  have hmap : MapsTo f u (interior t) := fun _ hy => (interior_subset hy).2
  have hfu : ContDiffOn ℝ n f u := hfs.mono fun _ hy => (interior_subset hy).1
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 (Nat.zero_le _))
  have hB1 : 1 ≤ max B 1 := le_max_right _ _
  intro i hi
  rw [← iteratedFDerivWithin_of_isOpen i hu hx]
  refine (norm_iteratedFDerivWithin_comp_le (hgt.mono interior_subset) hfu
    (Nat.cast_le.mpr hi) isOpen_interior.uniqueDiffOn hu.uniqueDiffOn hmap hx
    (C := A) (D := max B 1) ?_ ?_).trans ?_
  · intro j hj
    rw [iteratedFDerivWithin_of_isOpen j isOpen_interior (hmap hx)]
    exact hA j (hj.trans hi)
  · intro j hj hj'
    rw [iteratedFDerivWithin_of_isOpen j hu hx]
    exact (hB j (hj'.trans hi)).trans
      ((le_max_left _ _).trans (le_self_pow₀ hB1 (Nat.ne_of_gt hj)))
  · have hB0 : 0 ≤ max B 1 := zero_le_one.trans hB1
    gcongr

private theorem jet_unit {R : Type*} [NormedRing R] [CompleteSpace R]
    {a : R} (ha : ‖1 - a‖ < 1) : IsUnit a := by
  exact ⟨Units.oneSub (1 - a) ha, by rw [Units.val_oneSub, sub_sub_cancel]⟩

/-- The Neumann series gives invertibility throughout the open unit ball about the identity. -/
private theorem jet_equiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {A : E →L[ℝ] E}
    (hA : ‖A - ContinuousLinearMap.id ℝ E‖ < 1) :
    ∃ e : E ≃L[ℝ] E, (e : E →L[ℝ] E) = A := by
  have h : ‖1 - A‖ < 1 := by
    rw [norm_sub_rev]
    exact hA
  obtain ⟨u, hu⟩ := jet_unit h
  exact ⟨ContinuousLinearEquiv.ofUnit u, hu⟩

variable {d : ℕ}

private theorem jet_inv_smooth {A : Euc d →L[ℝ] Euc d}
    (hA : ‖A - ContinuousLinearMap.id ℝ (Euc d)‖ ≤ 1/2) :
    ContDiffAt ℝ ∞ ContinuousLinearMap.inverse A := by
  obtain ⟨e, he⟩ := jet_equiv (hA.trans_lt (by norm_num))
  rw [← he]
  exact contDiffAt_map_inverse e

/-- Compactness of the closed ball of radius `1/2` gives bounds independent of the chart. -/
private theorem jet_inv_bound (d n : ℕ) :
    ∃ M : ℝ, ∀ A : Euc d →L[ℝ] Euc d, ‖A - ContinuousLinearMap.id ℝ (Euc d)‖ ≤ 1/2 →
      ∀ i : ℕ, i ≤ n → ‖iteratedFDeriv ℝ i ContinuousLinearMap.inverse A‖ ≤ M := by
  let I := ContinuousLinearMap.id ℝ (Euc d)
  have h : ∀ i : ℕ, ∃ M : ℝ, ∀ A ∈ Metric.closedBall I (1/2),
      ‖iteratedFDeriv ℝ i ContinuousLinearMap.inverse A‖ ≤ M := by
    intro i
    apply (isCompact_closedBall I (1/2)).exists_bound_of_continuousOn
    intro A hA
    rw [Metric.mem_closedBall, dist_eq_norm] at hA
    exact ((jet_inv_smooth hA).continuousAt_iteratedFDeriv (by simp)).continuousWithinAt
  choose M hM using h
  obtain ⟨K, hK⟩ := ((finite_Iic n).image M).bddAbove
  refine ⟨K, fun A hA i hi => (hM i A ?_).trans (hK (mem_image_of_mem M hi))⟩
  rwa [Metric.mem_closedBall, dist_eq_norm]

/-- Both the inverse function theorem and the derivative identity hold near the image point. -/
private theorem jet_symm_local {g : OpenPartialHomeomorph (Euc d) (Euc d)}
    (hg : ContDiff ℝ ∞ g) {x : Euc d} (hx : x ∈ g.source)
    (hD : ‖fderiv ℝ g x - ContinuousLinearMap.id ℝ (Euc d)‖ ≤ 1/2) :
    ContDiffAt ℝ ∞ g.symm (g x) ∧
    fderiv ℝ g.symm =ᶠ[𝓝 (g x)] ContinuousLinearMap.inverse ∘ (fderiv ℝ g ∘ g.symm) := by
  let I := ContinuousLinearMap.id ℝ (Euc d)
  have hy := g.map_source hx
  have hlt : ‖fderiv ℝ g (g.symm (g x)) - I‖ < 1 := by
    rw [g.left_inv hx]
    exact hD.trans_lt (by norm_num)
  have hcont : ContinuousAt (fun y => ‖fderiv ℝ g (g.symm y) - I‖) (g x) :=
    (((hg.continuous_fderiv (by simp)).continuousAt.comp
      (g.continuousAt_symm hy)).sub continuousAt_const).norm
  have hloc : ∀ᶠ y in 𝓝 (g x), ContDiffAt ℝ ∞ g.symm y ∧
      fderiv ℝ g.symm y = ContinuousLinearMap.inverse (fderiv ℝ g (g.symm y)) := by
    filter_upwards [g.open_target.mem_nhds hy, hcont.eventually_lt continuousAt_const hlt]
      with y hyt hDy
    obtain ⟨e, he⟩ := jet_equiv hDy
    have hderiv : HasFDerivAt g (e : Euc d →L[ℝ] Euc d) (g.symm y) := by
      rw [he]
      exact (hg.differentiable (by simp) _).hasFDerivAt
    refine ⟨g.contDiffAt_symm hyt hderiv hg.contDiffAt, ?_⟩
    rw [← he, ContinuousLinearMap.inverse_equiv]
    exact (g.hasFDerivAt_symm hyt hderiv).fderiv
  exact ⟨hloc.self_of_nhds.1, hloc.mono fun _ h => h.2⟩

/-- Carry the estimates at all lower orders through the induction. -/
private theorem inverse_jet_le {d : ℕ} (n : ℕ) (C : ℝ) :
    ∃ K : ℝ, ∀ (g : OpenPartialHomeomorph (Euc d) (Euc d)),
      ContDiff ℝ ∞ g → ∀ x ∈ g.source,
      ‖fderiv ℝ g x - ContinuousLinearMap.id ℝ (Euc d)‖ ≤ 1/2 →
      ‖x‖ ≤ C →
      (∀ i : ℕ, i ≤ n → ‖iteratedFDeriv ℝ i g x‖ ≤ C) →
      ∀ i : ℕ, i ≤ n → ‖iteratedFDeriv ℝ i g.symm (g x)‖ ≤ K := by
  induction n with
  | zero =>
    refine ⟨C, ?_⟩
    intro g _ x hx _ hxC _ i hi
    rw [Nat.eq_zero_of_le_zero hi, norm_iteratedFDeriv_zero, g.left_inv hx]
    exact hxC
  | succ n ih =>
    obtain ⟨K, hK⟩ := ih
    obtain ⟨M, hM⟩ := jet_inv_bound d n
    -- First bound the derivatives of (Dg) ∘ g.symm through order n by B.
    -- Composing with operator inversion then controls order n + 1 of g.symm.
    let B : ℝ := n.factorial * C * (max K 1) ^ n
    refine ⟨max K (n.factorial * M * (max B 1) ^ n), ?_⟩
    intro g hg x hx hD hxC hC i hi
    have hprev := hK g hg x hx hD hxC fun j hj => hC j (Nat.le_succ_of_le hj)
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · apply le_max_of_le_right
      obtain ⟨hs, heq⟩ := jet_symm_local hg hx hD
      let F := fderiv ℝ g ∘ g.symm
      have hF : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
      have hcomp : ContDiffAt ℝ ∞ F (g x) := hF.contDiffAt.comp _ hs
      have hclose : ‖F (g x) - ContinuousLinearMap.id ℝ (Euc d)‖ ≤ 1/2 := by
        simpa only [F, Function.comp_apply, g.left_inv hx] using hD
      have hB : ∀ j : ℕ, j ≤ n → ‖iteratedFDeriv ℝ j F (g x)‖ ≤ B := by
        refine jet_comp_bound hF.contDiffAt hs ?_ hprev
        intro j hj
        rw [g.left_inv hx, norm_iteratedFDeriv_fderiv]
        exact hC (j + 1) (Nat.succ_le_succ hj)
      rw [← norm_iteratedFDeriv_fderiv, (heq.iteratedFDeriv ℝ n).eq_of_nhds]
      exact jet_comp_bound (jet_inv_smooth hclose) hcomp (hM _ hclose) hB n le_rfl
    · exact le_max_of_le_left (hprev i (Nat.le_of_lt_succ hi))

/-- Uniform inverse derivative bound for a Euclidean chart close to the identity
to first order at the base point. The bound on `x` controls order zero. -/
theorem inverse_jet {d : ℕ} (n : ℕ) (C : ℝ) :
    ∃ K : ℝ, ∀ (g : OpenPartialHomeomorph (Euc d) (Euc d)),
      ContDiff ℝ ∞ g → ∀ x ∈ g.source,
      ‖fderiv ℝ g x - ContinuousLinearMap.id ℝ (Euc d)‖ ≤ 1/2 →
      ‖x‖ ≤ C →
      (∀ i : ℕ, i ≤ n → ‖iteratedFDeriv ℝ i g x‖ ≤ C) →
      ContDiffAt ℝ ∞ g.symm (g x) ∧ ‖iteratedFDeriv ℝ n g.symm (g x)‖ ≤ K := by
  obtain ⟨K, hK⟩ := inverse_jet_le (d := d) n C
  refine ⟨K, ?_⟩
  intro g hg x hx hD hxC hC
  exact ⟨(jet_symm_local hg hx hD).1, hK g hg x hx hD hxC hC n le_rfl⟩

end Stacks.Short
