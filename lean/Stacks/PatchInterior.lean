-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PatchScale

@[expose] public noncomputable section

open Drum Set Metric
open scoped RealInnerProductSpace

namespace Stacks.Stretch.Collar
variable {d : ℕ} {D B : Set (Euc d)} {f : Euc d → ℝ} {L σ : ℝ}

def inward (f : Euc d → ℝ) (σ : ℝ) (a : Euc d) :=
  a + (σ / 2) • (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ f a)

variable (H : Collar D f B L)
include H

theorem taylor (a : Euc d) (ha : a ∈ closure D) (b : Euc d) (hb : b ∈ B) :
    |f b - f a - fderiv ℝ f a (b-a)| ≤ L * dist b a ^ 2 := by
  let T := B ∩ closedBall a (dist b a)
  have hc : Convex ℝ T := H.convex.inter (convex_closedBall _ _)
  have hh (z) (hz : z ∈ T) :
      ‖fderiv ℝ f z - fderiv ℝ f a‖ ≤ L * dist b a :=
    (H.lip z hz.1 a (H.includes ha)).trans (mul_le_mul_of_nonneg_left
      (mem_closedBall.mp hz.2) H.nonneg)
  have hm := hc.norm_image_sub_le_of_norm_fderiv_le'
    (fun z _ => H.defines.1.differentiable (by simp) z) hh
    (show a ∈ T from ⟨H.includes ha,mem_closedBall_self dist_nonneg⟩)
    (show b ∈ T from ⟨hb,mem_closedBall.mpr le_rfl⟩)
  rwa [Real.norm_eq_abs, ← dist_eq_norm,mul_assoc,← sq] at hm

theorem shifted (hs : 0 < σ) {a b : Euc d} (ha : a ∈ closure D)
    (hb : b ∈ Metric.ball (inward f σ a) (σ/8 * gauge f a)) :
    dist b a < σ * gauge f a ∧
      σ/2 * ‖fderiv ℝ f a‖^2 - σ/8 * gauge f a ^ 2 ≤ fderiv ℝ f a (b-a) := by
  let v := (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ f a)
  have hn : ‖v‖ = ‖fderiv ℝ f a‖ := (InnerProductSpace.toDual ℝ _).symm.norm_map _
  have hg := gauge_deriv H.defines ha
  have hp := gauge_pos H.defines ha
  have hv : fderiv ℝ f a v = ‖fderiv ℝ f a‖^2 := by
    have he : InnerProductSpace.toDual ℝ _ v = fderiv ℝ f a :=
      (InnerProductSpace.toDual ℝ _).apply_symm_apply _
    rw [← hn,← real_inner_self_eq_norm_sq,← InnerProductSpace.toDual_apply_apply,he]
  have hd := mem_ball.mp hb
  constructor
  · apply lt_of_le_of_lt (dist_triangle b (inward f σ a) a)
    rw [dist_eq_norm (inward f σ a),inward,add_sub_cancel_left,norm_smul,
      Real.norm_of_nonneg (half_pos hs).le]
    change dist b (inward f σ a) + σ / 2 * ‖v‖ < _
    rw [hn]
    linarith [mul_le_mul_of_nonneg_left hg hs.le,mul_pos hs hp]
  · have h := (fderiv ℝ f a).le_opNorm (b - inward f σ a)
    rw [Real.norm_eq_abs,← dist_eq_norm] at h
    have hlow := (neg_le_abs _).trans (h.trans (mul_le_mul hg hd.le dist_nonneg hp.le))
    have he : b - inward f σ a = b - a - (σ/2) • v := by unfold inward; abel
    rw [he,map_sub,map_smul,smul_eq_mul,hv] at hlow
    linarith

/-- A smaller disjoint ball, shifted inward by the defining gradient, gives
a fixed fraction of the full volume and lies in the required strip. -/
theorem interior (hs : 0 < σ) (hl : 20 * σ * (1+L) ≤ 1) {a : Euc d} (ha : a ∈ closure D)
    (hB : Metric.ball a (σ * gauge f a) ⊆ B) :
    Metric.ball (inward f σ a) (σ/8 * gauge f a) ⊆
      Metric.ball a (σ * gauge f a) ∩ {b ∈ D | f b ≤ 2 * gauge f a ^ 2} := by
  intro b hb
  obtain ⟨hd,hg⟩ := H.shifted hs ha hb
  have hbB := hB (mem_ball.mpr hd)
  have hL := H.nonneg
  have hp := gauge_pos H.defines ha
  have h₁ : σ ≤ 1 := by linarith [mul_nonneg hs.le hL]
  have h₂ : L * σ ≤ 1/8 := by linarith
  have ht := (H.taylor a ha b hbB).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ dist_nonneg hd.le 2) hL)
  have hv := (H.variation a ha b hbB).trans (mul_le_mul
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hd.le hL)) hd.le dist_nonneg (by positivity))
  refine ⟨mem_ball.mpr hd, ?_, ?_⟩
  · rw [H.defines.2.1]
    change 0 < f b
    have he := congrArg (fun t => σ/2 * t) (gauge_sq H.defines ha)
    linarith only [he,hg,(neg_le_abs _).trans ht,mul_pos hs (sq_pos_of_pos hp),
      mul_le_mul_of_nonneg_right h₂ (mul_pos hs (sq_pos_of_pos hp)).le,
      mul_le_mul_of_nonneg_right h₁ (side H.defines ha),side H.defines ha]
  · have h₃ : (1 + L * σ) * σ ≤ 1 := by
      nlinarith [mul_nonneg hs.le hL, mul_le_mul_of_nonneg_left h₁ (mul_nonneg hL hs.le)]
    linarith only [(le_abs_self _).trans hv,gauge_sq H.defines ha,sq_nonneg (‖fderiv ℝ f a‖),
      mul_le_mul_of_nonneg_right h₃ (sq_nonneg (gauge f a))]

end Stacks.Stretch.Collar
