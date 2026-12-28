-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.First
public import Stacks.PolytopeInterval
public import Drum.Proofs.ProjectionCylinder

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum
open scoped RealInnerProductSpace

namespace Stacks.Paper
open Ellipsoid

theorem plane_ball {e : Euc 2} (he : ‖e‖ = 1) {D : Set (Plane e)}
    (ho : IsOpen D) (hb : Bornology.IsBounded D) (hc : Convex ℝ D) :
    EmptyOrBall D := by
  rcases D.eq_empty_or_nonempty with h|h
  · exact .inl h
  have hn : Module.finrank ℝ (Plane e) = 1 := by
    have hf : Module.finrank ℝ (Plane e) + 1 = 2 := Projection.perpDim he
    omega
  let T : Plane e ≃ₗᵢ[ℝ] Euc 1 :=
    ((stdOrthonormalBasis ℝ (Plane e)).reindex (finCongr hn)).repr
  let V := T '' D
  have ho' : IsOpen V := T.toHomeomorph.isOpenMap _ ho
  have hb' : Bornology.IsBounded V := T.isometry.lipschitz.isBounded_image hb
  have hc' : Convex ℝ V := hc.linear_image T.toLinearEquiv.toLinearMap
  obtain ⟨a,b,hab,hs,_⟩ := Polytope.axis_interval (h.image T) ho' hb' hc'
  let m := (a+b)/2
  let r := (b-a)/2
  refine .inr ⟨T.symm (Polytope.axis m),r,by unfold r;linarith,?_⟩
  ext x
  let y := Polytope.axis.symm (T x)
  have hy : Polytope.axis y = T x := Polytope.axis.apply_symm_apply _
  have hd : dist x (T.symm (Polytope.axis m)) = |y-m| := by
    rw [← T.isometry.dist_eq, T.apply_symm_apply, ← hy, Polytope.axis.isometry.dist_eq, Real.dist_eq]
  have hx : x ∈ D ↔ y ∈ Polytope.axis ⁻¹' V := by
    rw [mem_preimage,hy]
    exact (T.injective.mem_set_image).symm
  rw [hx,hs,Metric.mem_ball,hd,mem_Ioo,abs_lt]
  unfold m r
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

theorem planar_ball_sections {U : Set (Euc 2)} (hu : IsBoundedPosOpen U)
    (hc : Convex ℝ U) : BallSections U := by
  let e := EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 2) 1
  have he : ‖e‖ = 1 := by simp [e]
  refine ⟨e,he,.of_forall fun t => plane_ball he ?_ ?_ ?_⟩
  · exact hu.1.preimage (continuous_const.add continuous_subtypeVal)
  · obtain ⟨r,hr⟩ := (Metric.isBounded_iff_subset_ball (0 : Euc 2)).mp hu.2.1
    refine (Metric.isBounded_iff_subset_ball (0 : Plane e)).mpr ⟨r,fun x hx => ?_⟩
    have hl := hr (show t • e + (x : Euc 2) ∈ U from hx)
    rw [Metric.mem_ball,dist_zero_right,add_comm] at hl
    rw [Metric.mem_ball,dist_zero_right]
    have h := Projection.perpNorm he x t
    nlinarith [norm_nonneg ((x : Euc 2) + t • e),sq_nonneg t]
  intro x hx y hy a b ha hb hab
  have hm := hc (show t • e + (x : Euc 2) ∈ U from hx)
    (show t • e + (y : Euc 2) ∈ U from hy) ha hb hab
  rw [smul_add,smul_add,add_add_add_comm,← add_smul,hab,one_smul] at hm
  exact hm

/-- The planar convex counting estimate follows internally from Theorem 1.1. -/
theorem planar_count : Stretch.PlanarCount := by
  intro U hu hc r hr
  have hf : IsFiniteVolOpen U := ⟨hu.1,hu.2.2,hu.2.1.measure_lt_top⟩
  have h := (ball_sections (by decide : 2 ≤ 2) hf (planar_ball_sections hu hc)).1
    (r^2) (by positivity)
  change (dirichletCount U (r^2) : ℝ) ≤ Stretch.c 2 * vol U * r^2
  norm_num [weylTerm,Stretch.c] at h ⊢
  exact h.le

end Stacks.Paper
