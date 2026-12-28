-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PatchUniform
public import Stacks.PatchSmooth

@[expose] public noncomputable section

open Drum MeasureTheory Set Metric
open scoped ContDiff

namespace Stacks.Stretch

variable {d : ℕ} {D B : Set (Euc d)} {f : Euc d → ℝ}

/-- The physical defining function includes the square of the shortest length. -/
def gauge (f : Euc d → ℝ) (x : Euc d) := Real.sqrt (f x + ‖fderiv ℝ f x‖^2)

theorem side (hf : Defines D f) {z : Euc d} (hz : z ∈ closure D) : 0 ≤ f z := by
  refine closure_minimal (s := D) (t := {z | 0 ≤ f z}) ?_
    (isClosed_le continuous_const hf.1.continuous) hz
  rw [hf.2.1]
  exact fun z h => (show 0 < f z from h).le

theorem gauge_sq (hf : Defines D f) {z : Euc d} (hz : z ∈ closure D) :
    gauge f z ^ 2 = f z + ‖fderiv ℝ f z‖ ^ 2 :=
  Real.sq_sqrt (add_nonneg (side hf hz) (sq_nonneg _))

theorem gauge_pos (hf : Defines D f) {z : Euc d} (hz : z ∈ closure D) : 0 < gauge f z := by
  apply Real.sqrt_pos.mpr
  by_cases h : z ∈ D
  · rw [hf.2.1] at h
    exact add_pos_of_pos_of_nonneg h (sq_nonneg _)
  · have hm : z ∈ frontier D := ⟨hz, fun hh => h (interior_subset hh)⟩
    exact add_pos_of_nonneg_of_pos (side hf hz)
      (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (hf.2.2 z hm)))

theorem gauge_deriv (hf : Defines D f) {z : Euc d} (hz : z ∈ closure D) :
    ‖fderiv ℝ f z‖ ≤ gauge f z := by
  apply le_of_sq_le_sq _ (gauge_pos hf hz).le
  rw [gauge_sq hf hz]
  exact le_add_of_nonneg_left (side hf hz)

/-- No convexity is required of the domain. Only the ambient region for
the derivative estimate needs to be convex. -/
structure Collar (D : Set (Euc d)) (f : Euc d → ℝ) (B : Set (Euc d)) (L : ℝ) : Prop where
  defines : Defines D f
  includes : closure D ⊆ B
  convex : Convex ℝ B
  nonneg : 0 ≤ L
  lip : ∀ a ∈ B, ∀ b ∈ B, ‖fderiv ℝ f a - fderiv ℝ f b‖ ≤ L * dist a b

theorem collar_exists (hf : Defines D f) (hd : Bornology.IsBounded D) :
    ∃ B L, Collar D f B L := by
  obtain ⟨R,hR⟩ := hd.closure.subset_closedBall (0 : Euc d)
  have hdf : ContDiff ℝ ∞ (fderiv ℝ f) := hf.1.fderiv_right (by simp)
  obtain ⟨L,hL⟩ := hdf.contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_closedBall (0 : Euc d) R) (isCompact_closedBall _ _)
  refine ⟨_,L,hf,hR,convex_closedBall _ _,L.coe_nonneg, fun a ha b hb => ?_⟩
  rw [← dist_eq_norm]
  exact hL.dist_le_mul a ha b hb

namespace Collar
variable {L : ℝ} (H : Collar D f B L)
include H

theorem deriv (a : Euc d) (ha : a ∈ closure D) (b : Euc d) (hb : b ∈ B) :
    ‖fderiv ℝ f b‖ ≤ ‖fderiv ℝ f a‖ + L * dist b a := by
  linarith [norm_sub_norm_le (fderiv ℝ f b) (fderiv ℝ f a), H.lip b hb a (H.includes ha)]

theorem variation (a : Euc d) (ha : a ∈ closure D) (b : Euc d) (hb : b ∈ B) :
    |f b - f a| ≤ (gauge f a + L * dist b a) * dist b a := by
  let T := B ∩ closedBall a (dist b a)
  have hc : Convex ℝ T := H.convex.inter (convex_closedBall _ _)
  have hh (z) (hz : z ∈ T) : ‖fderiv ℝ f z‖ ≤ gauge f a + L * dist b a :=
    (H.deriv a ha z hz.1).trans (add_le_add (gauge_deriv H.defines ha)
      (mul_le_mul_of_nonneg_left (mem_closedBall.mp hz.2) H.nonneg))
  have hm := hc.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => H.defines.1.differentiable (by simp) z) hh
    (show a ∈ T from ⟨H.includes ha,mem_closedBall_self dist_nonneg⟩)
    (show b ∈ T from ⟨hb,mem_closedBall.mpr le_rfl⟩)
  rwa [Real.norm_eq_abs,← dist_eq_norm] at hm

theorem upper (a : Euc d) (ha : a ∈ closure D) (b : Euc d) (hb : b ∈ closure D) :
    gauge f b ≤ gauge f a + (1 + L) * dist b a := by
  have hl := H.nonneg
  have hp := gauge_pos H.defines ha
  have h₁ := (le_abs_self _).trans (H.variation a ha b (H.includes hb))
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) (H.deriv a ha b (H.includes hb)) 2
  have h₃ := mul_le_mul_of_nonneg_right (gauge_deriv H.defines ha)
    (show 0 ≤ L * dist b a by positivity)
  apply le_of_sq_le_sq _ (by positivity)
  rw [gauge_sq H.defines hb]
  linarith only [h₁,h₂,h₃,gauge_sq H.defines ha, mul_nonneg hp.le (dist_nonneg (x := b) (y := a)),
    sq_nonneg (dist b a), mul_nonneg hl (sq_nonneg (dist b a))]

theorem continuous_scale (a : Euc d) (ha : a ∈ closure D) (b : Euc d) (hb : b ∈ closure D) :
    |gauge f a - gauge f b| ≤ (1 + L) * dist a b := by
  have h := H.upper a ha b hb
  rw [dist_comm] at h
  exact abs_sub_le_iff.mpr ⟨by linarith [H.upper b hb a ha], by linarith⟩

theorem slow {σ : ℝ} (hs : 0 < σ) (hl : 20 * σ * (1 + L) ≤ 1) :
    Patch.Slow (closure D) (fun z => σ * gauge f z) :=
  Patch.slow_of_lipschitz H.continuous_scale hs (add_nonneg zero_le_one H.nonneg) hl

end Collar
end Stacks.Stretch
