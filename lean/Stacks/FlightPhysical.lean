-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.FlightPatch
public import Stacks.PacketWeyl

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Edges Stacks.Patch.Spectrum Stacks.Packets Metric Stacks.Edges.Band
open scoped RealInnerProductSpace
namespace Stacks.Polytope.Sample
variable {d M : ℕ} {P : Body (d+1) M} {k R : ℝ} (Q : Sample P k R) (i : Fin Q.net.n)
open Window

def ratio := Q.radius i / Q.H.x.short

def refPoint := Q.H.origin (Q.net.c i)

theorem normalized_point (x : Euc (d+1)) :
    chartMap (Q.refPoint i) Q.H.x.reverseMap (Q.ratio i) x =
      Q.H.origin (Q.net.point i x) := by
  have he : Q.net.point i x = Q.net.c i + Q.radius i • x := rfl
  rw [chartMap,refPoint,he,Position.origin,Position.origin,add_sub_right_comm,
    map_add,map_smul]
  congr 1
  change Q.ratio i • Q.H.x.short • Q.H.x.A.symm x = _
  rw [map_smul,smul_smul,ratio,div_mul_cancel₀ _ Q.H.x.short_pos.ne']

theorem normalized_room (x : Euc (d+1)) :
    x ∈ (Q.table i).region ↔
      chartMap (Q.refPoint i) Q.H.x.reverseMap (Q.ratio i) x ∈ cell Q.H.walls := by
  rw [Q.table_region,Q.normalized_point,← Q.H.walls_eq]
  exact ⟨Q.H.origin_mem,fun h => by
    have hh := (Q.H.point _).mpr h
    change Q.H.forward _ ∈ P.region at hh
    rwa [Q.H.returned] at hh⟩

def idx (l : Fin M) : Fin (Q.table i).n := Position.label (P := P) l

theorem normalized_side (l : Fin M) (x : Euc (d+1)) :
    0 < (Q.table i).gap (Q.idx i l) x ↔
      ⟪Q.H.walls l,chartMap (Q.refPoint i) Q.H.x.reverseMap (Q.ratio i) x⟫ < 1 := by
  let j := Position.label (P := P) l
  rw [Q.normalized_point]
  have hh := Q.H.test j (Q.H.origin (Q.net.point i x))
  change _ ↔ ⟪P.normal j,Q.H.forward _⟫ < P.offset j at hh
  rw [Q.H.returned] at hh
  refine Iff.trans ?_ hh.symm
  change 0 < (P.zoom (Q.net.c i) (Q.radius_pos i)).gap j x ↔ _
  rw [Body.zoom_gap,lt_div_iff₀ (Q.radius_pos _),zero_mul,Body.gap,sub_pos]
  rfl

theorem normal_pairing (j : Fin P.n) (x : Euc (d+1)) :
    ⟪Q.H.normal j,Q.H.origin x⟫ = (P.gap j Q.H.z)⁻¹ * ⟪P.normal j,x-Q.H.z⟫ := by
  rw [Position.normal,real_inner_smul_left,LinearMap.adjoint_inner_left]
  change _ * ⟪_,Q.H.x.A (Q.H.x.A.symm _)⟫ = _
  rw [ContinuousLinearEquiv.apply_symm_apply]

theorem project_axis (j : Fin P.n) :
    projected Q.H.x.reverseMap (Q.H.normal j) (Q.ratio i) =
      (Q.radius i / P.gap j Q.H.z) • P.normal j := by
  apply ext_inner_right ℝ
  intro x
  rw [projected,real_inner_smul_left,ContinuousLinearMap.adjoint_inner_left,
    Position.normal,real_inner_smul_left,LinearMap.adjoint_inner_left,
    real_inner_smul_left]
  have he : Q.H.x.A (Q.H.x.reverseMap x) = Q.H.x.short • x := by
    change Q.H.x.A (Q.H.x.short • Q.H.x.A.symm x) = _
    rw [map_smul,ContinuousLinearEquiv.apply_symm_apply]
  change _ * (_ * ⟪_,Q.H.x.A (Q.H.x.reverseMap x)⟫) = _
  rw [he,real_inner_smul_right,ratio]
  have hp := Q.H.x.short_pos
  have hz := Q.H.gap_pos j
  field_simp

theorem normalized_norm (l : Fin M) :
    (Q.table i).normal (Q.idx i l) =
      ‖projected Q.H.x.reverseMap (Q.H.walls l) (Q.ratio i)‖⁻¹ •
        projected Q.H.x.reverseMap (Q.H.walls l) (Q.ratio i) := by
  rw [Position.walls,project_axis,norm_smul,P.unit,mul_one,
    Real.norm_of_nonneg (div_pos (Q.radius_pos i) (Q.H.gap_pos _)).le,
    inv_smul_smul₀ (div_pos (Q.radius_pos i) (Q.H.gap_pos _)).ne']
  rfl

theorem normalized_shift (l : Fin M) :
    (Q.table i).offset (Q.idx i l) = (1 - ⟪Q.H.walls l,Q.refPoint i⟫) /
      ‖projected Q.H.x.reverseMap (Q.H.walls l) (Q.ratio i)‖ := by
  rw [Position.walls,project_axis,norm_smul,P.unit,mul_one,
    Real.norm_of_nonneg (div_pos (Q.radius_pos i) (Q.H.gap_pos _)).le,refPoint,
    normal_pairing Q,inner_sub_right]
  let j := Position.label (P := P) l
  change P.gap j (Q.net.c i) / Q.radius i = _
  have hz := Q.H.gap_pos j
  have hp := Q.radius_pos i
  dsimp only [j] at *
  field_simp
  unfold Body.gap
  ring

end Stacks.Polytope.Sample
