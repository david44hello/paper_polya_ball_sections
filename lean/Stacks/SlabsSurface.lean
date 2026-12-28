-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.SlabsCoordinates

@[expose] public section

noncomputable section
namespace Stacks.Slabs

open Drum MeasureTheory Filter Set Topology Stacks.Stretch
open scoped ContDiff ENNReal RealInnerProductSpace

variable {d : ℕ}

/-! Finiteness of Hausdorff area for a compact regular level surface.
Strict differentiability gives a local graph estimate without choosing
implicit functions or requiring global graph coordinates. -/

theorem zero_on_frontier {U : Set (Euc d)} {f : Euc d → ℝ} (hf : Defines U f)
    {x : Euc d} (hx : x ∈ frontier U) : f x = 0 := by
  have ho : IsOpen U := hf.2.1.symm ▸ isOpen_lt continuous_const hf.1.continuous
  rw [ho.frontier_eq] at hx
  have hsub : U ⊆ {y | 0 ≤ f y} := by
    rw [hf.2.1]
    exact fun y hy => (show 0 < f y from hy).le
  exact le_antisymm (le_of_not_gt fun h => hx.2 (by rw [hf.2.1]; exact h))
    (closure_minimal hsub (isClosed_le continuous_const hf.1.continuous) hx.1)

theorem finite_patch {B : Set (Euc (d+1))} (hb : Bornology.IsBounded B)
    (F : Chart d) (h : ∀ x ∈ B, ∀ y ∈ B, dist x y ≤ 2 * dist (base F x) (base F y)) :
    μH[(d : ℝ)] B < ⊤ := by
  let p : B → Euc d := fun x => base F x
  have ha : AntilipschitzWith 2 p := by
    apply AntilipschitzWith.of_le_mul_dist
    intro x y
    simp only [NNReal.coe_ofNat]
    exact h x x.property y y.property
  have hp : Bornology.IsBounded (p '' univ) := by
    refine ((base_lipschitz F).isBounded_image hb).subset ?_
    rintro _ ⟨x,_,rfl⟩
    exact ⟨x,x.property,rfl⟩
  have hd : 0 ≤ (d : ℝ) := by positivity
  have he := (isometry_subtypeVal (s := B)).hausdorffMeasure_image (.inl hd) univ
  rw [show (Subtype.val : B → Euc (d+1)) '' univ = B by ext; simp] at he
  have hμ : μH[(d : ℝ)] (p '' univ) < ⊤ := hp.measure_lt_top
  exact he.trans_lt ((ha.le_hausdorffMeasure_image hd univ).trans_lt
    (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hd ENNReal.coe_ne_top) hμ))

theorem surface_finite {U : Set (Euc (d+1))} (hu : Smooth U) :
    μH[(d : ℝ)] (frontier U) < ⊤ := by
  obtain ⟨_,hc,f,hf⟩ := hu
  apply hc.measure_lt_top_of_nhdsWithin
  intro z hz
  let g := (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ f z)
  have hg : InnerProductSpace.toDual ℝ _ g = fderiv ℝ f z :=
    (InnerProductSpace.toDual ℝ _).apply_symm_apply _
  have hp : 0 < ‖g‖ := by
    apply norm_pos_iff.mpr
    intro h
    apply hf.2.2 z hz
    rw [← hg, h, map_zero]
  have he : ‖‖g‖⁻¹ • g‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hp.ne']
  obtain ⟨F,hF⟩ := chart_of_unit he
  have hd := hf.1.hasStrictFDerivAt (x := z) (by simp)
  obtain ⟨T,ht,happrox⟩ := hd.approximates_deriv_on_nhds
    (c := ⟨‖g‖ / 2, by positivity⟩) (.inr (half_pos hp))
  refine ⟨T ∩ frontier U, mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
    ⟨T,ht,Subset.rfl⟩, finite_patch (hc.isBounded.subset inter_subset_right) F ?_⟩
  intro x hx y hy
  have h := happrox x hx.1 y hy.1
  rw [zero_on_frontier hf hx.2, zero_on_frontier hf hy.2, sub_zero, zero_sub, norm_neg,
    ← hg, InnerProductSpace.toDual_apply_apply, Real.norm_eq_abs, ← dist_eq_norm] at h
  change |⟪g,x-y⟫| ≤ ‖g‖ / 2 * dist x y at h
  have hδ : |height F x - height F y| ≤ dist x y / 2 := by
    rw [hF, hF, ← inner_sub_right, real_inner_smul_left, abs_mul,
      abs_of_pos (inv_pos.mpr hp), inv_mul_le_iff₀ hp]
    linarith
  have hs := pow_le_pow_left₀ (abs_nonneg _) hδ 2
  rw [sq_abs] at hs
  nlinarith [dist_sq F x y, dist_nonneg (x := base F x) (y := base F y)]

theorem image_surface_finite {U : Set (Euc (d+1))} (hu : Smooth U) (A : Stretch.Map (d+1)) :
    μH[(d : ℝ)] (frontier (A '' U)) < ⊤ := by
  have he : A '' frontier U = frontier (A '' U) := A.toHomeomorph.image_frontier _
  rw [← he]
  have hd : 0 ≤ (d : ℝ) := by positivity
  exact (A.toContinuousLinearMap.lipschitzWith.hausdorffMeasure_image_le hd _).trans_lt
    (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hd ENNReal.coe_ne_top) (surface_finite hu))

end Stacks.Slabs
end
