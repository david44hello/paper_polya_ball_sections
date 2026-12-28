-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.Core
public import Drum.Analysis

@[expose] public noncomputable section
open Drum MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace Stacks.Micro

/-- The pullback of the Euclidean metric by `e`, evaluated on constant vectors. -/
def metric {d : ℕ} (e : Euc d → Euc d) (v w x : Euc d) : ℝ :=
  ⟪fderiv ℝ e x v, fderiv ℝ e x w⟫

theorem metric_smooth {d : ℕ} {e : Euc d → Euc d} (he : ContDiff ℝ ∞ e) (v w : Euc d) :
    ContDiff ℝ ∞ (metric e v w) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ e) := he.fderiv_right (by simp)
  exact (hd.clm_apply (contDiff_const (c := v))).inner ℝ (hd.clm_apply (contDiff_const (c := w)))

theorem metric_pos {d : ℕ} {e : Euc d → Euc d} {x v : Euc d}
    (he : IsUnit (fderiv ℝ e x)) (hv : v ≠ 0) : 0 < metric e v v x := by
  obtain ⟨u, hu⟩ := he
  unfold metric
  rw [← hu, real_inner_self_eq_norm_sq]
  refine sq_pos_of_pos (norm_pos_iff.mpr fun h => hv ?_)
  apply (ContinuousLinearEquiv.ofUnit u).injective
  rw [map_zero]
  exact h

private theorem metric_fderiv_apply {d : ℕ} {e : Euc d → Euc d}
    (he : ContDiff ℝ ∞ e) (x v w u : Euc d) :
    fderiv ℝ (metric e v w) x u =
      ⟪fderiv ℝ e x v, fderiv ℝ (fderiv ℝ e) x u w⟫ +
      ⟪fderiv ℝ (fderiv ℝ e) x u v, fderiv ℝ e x w⟫ := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ e) := he.fderiv_right (by simp)
  have h (a : Euc d) : HasFDerivAt (fun z => fderiv ℝ e z a)
      ((fderiv ℝ (fderiv ℝ e) x).flip a) x := by
    simpa using (hd.differentiable (by simp) x).hasFDerivAt.clm_apply
      (hasFDerivAt_const a x (𝕜 := ℝ))
  unfold metric
  rw [((h v).inner ℝ (h w)).fderiv]
  rfl

private theorem inner_bound {d : ℕ} {a b : Euc d} {r s : ℝ}
    (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ s) : |⟪a, b⟫| ≤ r * s :=
  (abs_real_inner_le_norm a b).trans
    (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))

/-- The first two derivatives of the displacement control the metric error
and its first derivative uniformly in the base point. -/
theorem metric_limit {d : ℕ} (e : ℕ → Euc d → Euc d)
    (hs : ∀ j, ContDiff ℝ ∞ (e j))
    (hc : ∀ n : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ x : Euc d,
      ‖iteratedFDeriv ℝ n (fun z => e j z - z) x‖ ≤ ε) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ x v w : Euc d,
      |metric (e j) v w x - ⟪v,w⟫| ≤ ε * ‖v‖ * ‖w‖ ∧
      ‖fderiv ℝ (metric (e j) v w) x‖ ≤ ε * ‖v‖ * ‖w‖ := by
  intro ε hε
  filter_upwards [hc 1 (min 1 (ε / 3)) (by positivity), hc 2 (ε / 4) (by positivity)]
    with j h₁ h₂ x v w
  let I := ContinuousLinearMap.id ℝ (Euc d)
  let A := fderiv ℝ (e j) x
  let B := fderiv ℝ (fderiv ℝ (e j)) x
  -- The first derivative of the displacement is De - I, so its second is D²e.
  have hd : fderiv ℝ (fun z => e j z - id z) = fun z => fderiv ℝ (e j) z - I := by
    funext z
    rw [fderiv_fun_sub ((hs j).differentiable (by simp) z) differentiableAt_id, fderiv_id]
  have hAI : ‖A - I‖ ≤ min 1 (ε / 3) := by
    have h : ‖fderiv ℝ (fun z => e j z - id z) x‖ ≤ min 1 (ε / 3) := by
      rw [← norm_iteratedFDeriv_one]
      exact h₁ x
    rwa [hd] at h
  have hB : ‖B‖ ≤ ε / 4 := by
    have h : ‖fderiv ℝ (fderiv ℝ (fun z => e j z - id z)) x‖ ≤ ε / 4 := by
      rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
      exact h₂ x
    rwa [hd, fderiv_sub_const] at h
  have hA : ‖A‖ ≤ 2 := by
    calc
      ‖A‖ ≤ ‖A - I‖ + ‖I‖ := norm_le_norm_sub_add _ _
      _ ≤ 1 + 1 := add_le_add (hAI.trans (min_le_left _ _)) ContinuousLinearMap.norm_id_le
      _ = 2 := by norm_num
  have hnear (a : Euc d) : ‖A a - a‖ ≤ ε / 3 * ‖a‖ :=
    (A - I).le_of_opNorm_le (hAI.trans (min_le_right _ _)) a
  have hbound (a : Euc d) := A.le_of_opNorm_le hA a
  constructor
  · change |⟪A v, A w⟫ - ⟪v, w⟫| ≤ _
    calc
      _ = |⟪A v, A w - w⟫ + ⟪A v - v, w⟫| := by
        rw [inner_sub_right, inner_sub_left]
        congr 1
        ring
      _ ≤ 2 * ‖v‖ * (ε / 3 * ‖w‖) + ε / 3 * ‖v‖ * ‖w‖ :=
        (abs_add_le _ _).trans (add_le_add (inner_bound (hbound v) (hnear w))
          (inner_bound (hnear v) (le_refl ‖w‖)))
      _ = ε * ‖v‖ * ‖w‖ := by ring
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
    have hsecond (a : Euc d) : ‖B u a‖ ≤ ε / 4 * ‖u‖ * ‖a‖ :=
      (B u).le_of_opNorm_le (B.le_of_opNorm_le hB u) a
    rw [Real.norm_eq_abs, metric_fderiv_apply (hs j)]
    calc
      _ ≤ 2 * ‖v‖ * (ε / 4 * ‖u‖ * ‖w‖) + ε / 4 * ‖u‖ * ‖v‖ * (2 * ‖w‖) :=
        (abs_add_le _ _).trans (add_le_add (inner_bound (hbound v) (hsecond w))
          (inner_bound (hsecond v) (hbound w)))
      _ = ε * ‖v‖ * ‖w‖ * ‖u‖ := by ring

end Stacks.Micro
