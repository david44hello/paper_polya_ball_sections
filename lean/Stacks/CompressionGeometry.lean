-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Drum.Proofs.Axial
public import Stacks.Ball
public import Stacks.Ellipsoid
public import Stacks.CompressionTrace

@[expose] public noncomputable section
open Drum Drum.Axial Real MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace Stacks.Compression

variable {n d m : ℕ}

variable {U : Set (Euc d)}

theorem transverse (R : Direction d) (t : ℝ) (z : Plane d) :
    coords R (t,z) = t • coords R (1,0) + coords R (0,z) := by
  rw [← map_smul,← map_add]
  simp

theorem section_in_frame (R : Direction d) (t : ℝ)
    (h : Ellipsoid.EmptyOrBall (Ellipsoid.slice U (coords R (1,0)) t)) :
    Ellipsoid.EmptyOrBall (sectionAt R U t) := by
  let e := coords R (1,0)
  let F : Plane d → Ellipsoid.Plane e := fun z =>
    ⟨coords R (0,z),Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (by
      unfold e; rw [coords_inner,inner_zero_right]; ring)⟩
  have he : sectionAt R U t = F ⁻¹' Ellipsoid.slice U e t := by
    ext z
    exact iff_of_eq (congrArg (· ∈ U) (transverse R t z))
  rw [he]
  rcases h with h|⟨c,r,hr,h⟩
  · left
    unfold e
    rw [h,preimage_empty]
  right
  obtain ⟨⟨s,z⟩,hz⟩ := (coords R).surjective c.val
  have h0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp c.property
  rw [← hz,coords_inner,inner_zero_right,mul_one,add_zero] at h0
  subst s
  refine ⟨z,r,hr,?_⟩
  change F ⁻¹' Ellipsoid.slice U (coords R (1,0)) t = _
  rw [h]
  ext y
  rw [mem_preimage,Metric.mem_ball,Metric.mem_ball]
  have hdist : dist (F y) c = dist y z := by
    change dist (coords R (0,y)) (c : Euc d) = _
    rw [← hz,dist_eq_norm,dist_eq_norm,← map_sub,show ((0,y) - (0,z) : ℝ × Plane d) =
      (0,y-z) by simp]
    nlinarith [coords_norm R 0 (y-z),norm_nonneg (coords R (0,y-z)), norm_nonneg (y-z)]
  rw [hdist]

theorem frame (hd : 2 ≤ d) (h : Ellipsoid.BallSections U) :
    ∃ R : Direction d, ∀ᵐ t, Ellipsoid.EmptyOrBall (sectionAt R U t) := by
  obtain ⟨e,he,hs⟩ := h
  obtain ⟨R,rfl⟩ := direction hd he
  exact ⟨R,hs.mono (section_in_frame R)⟩

theorem scale_sections (R : Direction d) {a : ℝ} (ha : 0 < a)
    (hs : ∀ᵐ t, Ellipsoid.EmptyOrBall (sectionAt R U t)) :
    ∀ᵐ t, Ellipsoid.EmptyOrBall (sectionAt R (dilateSet a U) t) := by
  have hh : ∀ᵐ t, Ellipsoid.EmptyOrBall (sectionAt R U (a⁻¹*t)) := by
    rw [ae_iff] at hs ⊢
    change volume ((fun t => a⁻¹*t) ⁻¹' {t | ¬Ellipsoid.EmptyOrBall (sectionAt R U t)}) = 0
    rw [Real.volume_preimage_mul_left (inv_ne_zero ha.ne'),hs,mul_zero]
  filter_upwards [hh] with t ht
  have he (z : Plane d) : z ∈ sectionAt R (dilateSet a U) t ↔
      a⁻¹ • z ∈ sectionAt R U (a⁻¹*t) := by
    change a⁻¹ • coords R (t,z) ∈ U ↔ coords R (a⁻¹*t,a⁻¹ • z) ∈ U
    rw [← map_smul]
    rfl
  rcases ht with ht|⟨c,r,hr,ht⟩
  · left
    ext z
    rw [he,ht]
    simp
  refine Or.inr ⟨a • c,a*r,mul_pos ha hr,?_⟩
  ext z
  have hh' := dist_smul₀ a (a⁻¹ • z) c
  rw [smul_inv_smul₀ ha.ne',Real.norm_of_nonneg ha.le] at hh'
  rw [he,ht,Metric.mem_ball,Metric.mem_ball,hh',mul_lt_mul_iff_right₀ ha]

/-- A single cylinder lies in the dilated open set at every nearby scale.
Only openness and a single interior point are used. -/
theorem cylinder (R : Direction d) (hu : IsFiniteVolOpen U) {r : ℝ} (hr : 0 < r) :
    ∃ (I : Set ℝ) (B : Set (Plane d)), MeasurableSet I ∧ 0 < volume I ∧
      volume I < ⊤ ∧ IsOpen B ∧ B.Nonempty ∧
      ∀ᶠ a in 𝓝 r, ∀ t ∈ I, B ⊆ sectionAt R (dilateSet a U) t := by
  obtain ⟨x,hx⟩ := nonempty_of_measure_ne_zero hu.2.1.ne'
  obtain ⟨⟨s,z⟩,hz⟩ := (coords R).surjective (r • x)
  let F : ℝ × ℝ × Plane d → Euc d := fun p => p.1⁻¹ • coords R p.2
  have hF : ContinuousAt F (r,s,z) := by
    unfold F
    fun_prop (disch := exact hr.ne')
  have hmem : F (r,s,z) ∈ U := by simpa [F,hz,inv_smul_smul₀ hr.ne'] using hx
  obtain ⟨J,hJ,K,hK,h⟩ := mem_nhds_prod_iff.mp (hF.preimage_mem_nhds (hu.1.mem_nhds hmem))
  obtain ⟨T,hT,Y,hY,ht⟩ := mem_nhds_prod_iff.mp hK
  obtain ⟨w,hw,hi⟩ := Metric.mem_nhds_iff.mp hT
  obtain ⟨B,hB,ho,hb⟩ := mem_nhds_iff.mp hY
  refine ⟨Metric.ball s w,B,measurableSet_ball,Metric.measure_ball_pos volume _ hw,
    measure_ball_lt_top,ho,⟨z,hb⟩,?_⟩
  filter_upwards [hJ] with a ha
  exact fun t ht' y hy => h (show (a,t,y) ∈ J ×ˢ K from ⟨ha,ht ⟨hi ht',hB hy⟩⟩)

end Stacks.Compression
