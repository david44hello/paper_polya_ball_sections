-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.SlabsSurface
public import Stacks.PatchSequence

@[expose] public noncomputable section

open Drum Set Metric MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace Stacks.LocalCount
open Slabs

variable {d : ℕ} {r : ℝ}

/-- A dimension-dependent bound suffices here. No equality of the volume
and normalized Hausdorff measures is needed. -/
def unitWall (d : ℕ) : ℝ :=
  (μH[(d : ℝ)] (Metric.ball (0 : Euc d) 1)).toReal

theorem flat_ball (d : ℕ) (x : Euc d) (hr : 0 < r) :
    (μH[(d : ℝ)] (Metric.ball x r)).toReal = r^d * unitWall d := by
  unfold unitWall
  have he : (d : ℝ) = (Module.finrank ℝ (Euc d) : ℝ) := by rw [finrank_euclideanSpace_fin]
  rw [he,Measure.addHaar_ball_of_pos _ _ hr,finrank_euclideanSpace_fin,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg hr.le _)]

theorem projected {B : Set (Euc (d+1))} {a : Euc (d+1)} (hr : 0 < r)
    (hb : B ⊆ Metric.ball a r) (F : Chart d)
    (h : ∀ x ∈ B, ∀ y ∈ B, dist x y ≤ 2 * dist (base F x) (base F y)) :
    (μH[(d : ℝ)] B).toReal ≤ (2:ℝ)^d * (r^d * unitWall d) := by
  let p : B → Euc d := fun x => base F x
  have ha : AntilipschitzWith 2 p := by
    apply AntilipschitzWith.of_le_mul_dist
    intro x y
    simp only [NNReal.coe_ofNat]
    exact h x x.property y y.property
  have hp : p '' univ ⊆ Metric.ball (base F a) r := by
    rintro _ ⟨x,_,rfl⟩
    have hh := (base_lipschitz F).dist_le_mul x a
    rw [NNReal.coe_one,one_mul] at hh
    exact Metric.mem_ball.mpr (hh.trans_lt (Metric.mem_ball.mp (hb x.property)))
  have hd : 0 ≤ (d : ℝ) := by positivity
  have he := (isometry_subtypeVal (s := B)).hausdorffMeasure_image (.inl hd) univ
  rw [show (Subtype.val : B → Euc (d+1)) '' univ = B by ext; simp] at he
  have hμ : μH[(d : ℝ)] (Metric.ball (base F a) r) < ⊤ := isBounded_ball.measure_lt_top
  rw [he, ← flat_ball d (base F a) hr]
  refine le_trans (ENNReal.toReal_mono ?_ ((ha.le_hausdorffMeasure_image hd univ).trans
    (mul_le_mul_right (measure_mono hp) _))) ?_
  · exact (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hd ENNReal.coe_ne_top) hμ).ne
  · simp [ENNReal.toReal_mul]

end Stacks.LocalCount

namespace Stacks.Stretch.Collar
open Slabs LocalCount
variable {d : ℕ} {U B : Set (Euc d)} {f : Euc d → ℝ} {L σ : ℝ} (H : Collar U f B L)
  {a : Euc d}
include H

theorem near_wall (hs : 0 < σ) (hl : 20 * σ * (1+L) ≤ 1)
    (ha : a ∈ closure U) {x : Euc d} (hx : x ∈ frontier U)
    (hd : dist x a ≤ 5 * σ * gauge f a) :
    gauge f a / 2 ≤ ‖fderiv ℝ f a‖ := by
  have hL := H.nonneg
  have hp := gauge_pos H.defines ha
  have ht := (H.variation a ha x (H.includes hx.1)).trans (mul_le_mul
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hd hL)) hd dist_nonneg (by positivity))
  rw [zero_on_frontier H.defines hx,zero_sub,abs_neg,abs_of_nonneg (side H.defines ha)] at ht
  have h₁ : 5 * σ * L ≤ 1/4 := by linarith
  have h₂ : 5 * σ ≤ 1/4 := by linarith [mul_nonneg hs.le hL]
  have h₃ : gauge f a + L * (5*σ*gauge f a) ≤ 5/4 * gauge f a := by
    linarith [mul_le_mul_of_nonneg_right h₁ hp.le]
  have h₄ := ht.trans (mul_le_mul h₃ (mul_le_mul_of_nonneg_right h₂ hp.le)
    (by positivity) (by positivity))
  apply le_of_sq_le_sq _ (norm_nonneg _)
  linarith only [gauge_sq H.defines ha,h₄,sq_nonneg (gauge f a)]

theorem flatness (hl : 20 * σ * (1+L) ≤ 1) (hs : 0 < σ) (ha : a ∈ closure U)
    {x y : Euc d} (hx : x ∈ frontier U) (hy : y ∈ frontier U)
    (hd : dist x a ≤ 5 * σ * gauge f a) (he : dist y a ≤ 5 * σ * gauge f a) :
    |fderiv ℝ f a (x-y)| ≤ ‖fderiv ℝ f a‖ / 2 * dist x y := by
  let D := B ∩ Metric.closedBall a (5*σ*gauge f a)
  have hc : Convex ℝ D := H.convex.inter (convex_closedBall _ _)
  have bound (z) (hz : z ∈ D) :
      ‖fderiv ℝ f z - fderiv ℝ f a‖ ≤ ‖fderiv ℝ f a‖ / 2 := by
    refine (H.lip _ hz.1 _ (H.includes ha)).trans
      ((mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hz.2) H.nonneg).trans ?_)
    linarith [mul_le_mul_of_nonneg_right (show 5 * σ * L ≤ 1/4 by linarith)
      (gauge_pos H.defines ha).le,H.near_wall hs hl ha hx hd]
  have h := hc.norm_image_sub_le_of_norm_fderiv_le'
    (fun z _ => H.defines.1.differentiable (by simp) z) bound
    ⟨H.includes hy.1,Metric.mem_closedBall.mpr he⟩ ⟨H.includes hx.1,Metric.mem_closedBall.mpr hd⟩
  rwa [zero_on_frontier H.defines hx,zero_on_frontier H.defines hy,
    sub_zero,zero_sub,norm_neg, Real.norm_eq_abs,← dist_eq_norm] at h

end Stacks.Stretch.Collar
