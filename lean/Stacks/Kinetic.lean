-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Drum.Analysis
public import Drum.Proofs.AxialAdapt

@[expose] public noncomputable section
open Drum Drum.Axial Real
open scoped RealInnerProductSpace

namespace Stacks.Kinetic
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-! The kinetic change for Lemma B3.1 is made before restricting to the
local space. Its reciprocal has squared norm I + M. We project the
reciprocal image of the middle slice onto the local space, retaining the
perpendicular residual as a separate trace term. -/

def attenuate (P : Exterior H) := LinearMap.id (R := ℝ) + ((√2)⁻¹ - 1) • P.M
def restore (P : Exterior H) := LinearMap.id (R := ℝ) + (√2 - 1) • P.M

theorem restore_attenuate (P : Exterior H) (u : H) :
    restore P (attenuate P u) = u := by
  have hs : (0:ℝ) < √2 := by positivity
  simp only [restore,attenuate,LinearMap.add_apply,LinearMap.id_apply,LinearMap.smul_apply,
    map_add,map_smul,P.idem]
  rw [smul_add,smul_smul,← add_assoc,add_assoc u,← add_smul,add_assoc u,← add_smul]
  rw [show √2-1+((√2)⁻¹-1)+((√2)⁻¹-1)*(√2-1) = (0:ℝ) by field_simp; ring,zero_smul,add_zero]

theorem restore_symm (P : Exterior H) (u v : H) :
    ⟪restore P u,v⟫ = ⟪u,restore P v⟫ := by
  simp only [restore,LinearMap.add_apply,LinearMap.id_apply,LinearMap.smul_apply,
    inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,P.symm]

theorem norm_attenuate (P : Exterior H) (u : H) :
    ‖attenuate P u‖^2 = ‖u‖^2 - 1/2*‖P.M u‖^2 := by
  have hs : (0:ℝ) < √2 := by positivity
  change ‖u + ((√2)⁻¹-1) • P.M u‖^2 = _
  rw [P.shift_norm, show 2*((√2)⁻¹-1)+((√2)⁻¹-1)^2 = -(1:ℝ)/2 by
    field_simp; nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]]
  ring

theorem norm_restore (P : Exterior H) (u : H) :
    ‖restore P u‖^2 = ‖u‖^2 + ‖P.M u‖^2 := by
  change ‖u + (√2-1) • P.M u‖^2 = _
  rw [P.shift_norm, show 2*(√2-1)+(√2-1)^2 = (1:ℝ) by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)], one_mul]

theorem young (a b : H) : ‖a+b‖^2 ≤ 5/2*‖a‖^2 + 5/3*‖b‖^2 := by
  have h := sq_nonneg ‖(3:ℝ) • a - (2:ℝ) • b‖
  rw [norm_sub_sq_real,norm_smul,norm_smul,Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0:ℝ)<3),abs_of_pos (by norm_num : (0:ℝ)<2),
    real_inner_smul_left,real_inner_smul_right] at h
  rw [norm_add_sq_real]
  linarith

variable {L : Free H}

def B (J : Slab L) := (restore L.P).comp (J.χ.M.comp L.S)

theorem B_bound (J : Slab L) : SquareBound (B J) (J.tr + J.cross) := by
  intro k f hf
  simp only [B, LinearMap.comp_apply,norm_restore,Finset.sum_add_distrib]
  exact add_le_add (J.traceHS k f hf) (J.crossHS k f hf)

theorem square (L : Free H) (u : H) : L.S (L.S u) = L.F u := by
  apply ext_inner_right ℝ
  intro v
  rw [L.symm, L.square]

theorem B_adj (J : Slab L) {u : H} (hu : restore L.P u ∈ J.support) (z : H) :
    ⟪L.S (restore L.P u),z⟫ = ⟪u,B J z⟫ := by
  rw [J.adjoint hu, restore_symm]
  rfl

theorem sharp_mod (J : Slab L) {u : H} (hu : u ∈ J.support) :
    ‖L.F u‖^2 - 5/3*‖J.CM u‖^2 ≤ ‖B J (L.S u)‖^2 + 5/2 * ‖J.inside u‖^2 := by
  have ho : J.outside u = - L.P.M (J.T u) := by
    rw [← J.outer, Axial.comm, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      J.mem.mp hu, map_sub, L.kill', zero_sub]
    rfl
  have hb : B J (L.S u) = restore L.P (J.T u) := by
    simp only [B, LinearMap.comp_apply, square, Slab.T]
  rw [hb,norm_restore,J.comm_norm hu,J.comm_split,ho,norm_neg]
  linarith only [young (J.inside u) (J.CM u)]

/-- Regularize in the transformed metric. The added term in the dual
witness is nonnegative because the midpoint belongs to the local space. -/
def form (L : Free H) (ρ : ℝ) : LinearMap.BilinForm ℝ H :=
  let T := L.S.comp (restore L.P)
  LinearMap.compl₂ ((innerₗ H).comp T) T + ρ • innerₗ H

theorem form_apply (L : Free H) (ρ : ℝ) (u v : H) :
    form L ρ u v = ⟪L.S (restore L.P u),L.S (restore L.P v)⟫ + ρ * ⟪u,v⟫ := rfl

theorem form_pos (L : Free H) {ρ : ℝ} (hρ : 0 < ρ) {u : H} (hu : u ≠ 0) :
    0 < form L ρ u u := by
  rw [form_apply,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
  have := norm_pos_iff.mpr hu
  positivity

theorem form_short (L : Free H) {ρ : ℝ} (hρ : 0 < ρ) {m : ℕ} {f : Fin m → H}
    (hf : Normal (form L ρ) f) : Short (fun i => L.S (restore L.P (f i))) := by
  intro a
  rw [← normal_sum hf a,form_apply,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
  simp only [map_sum,map_smul]
  exact le_add_of_nonneg_right (by positivity)

variable (X : Submodule ℝ H) [FiniteDimensional ℝ X]

def Q : H →ₗ[ℝ] H := X.starProjection.toLinearMap

theorem Q_mem (v : H) : Q X v ∈ X := X.starProjection_apply_mem v

theorem Q_inner {u : H} (hu : u ∈ X) (v : H) : ⟪u,Q X v⟫ = ⟪u,v⟫ := by
  have h := X.starProjection_inner_eq_zero v u hu
  rw [inner_sub_left, sub_eq_zero] at h
  rw [real_inner_comm (Q X v) u, real_inner_comm v u]
  exact h.symm

theorem Q_sq (v : H) : ‖Q X v‖^2 + ‖v - Q X v‖^2 = ‖v‖^2 := by
  have h := Q_inner X (Q_mem X v) v
  rw [real_inner_self_eq_norm_sq,real_inner_comm] at h
  rw [norm_sub_sq_real]
  linarith

def aux (J : Slab L) := (Q X).comp ((B J).comp L.S)

def errorMap (J : Slab L) :=
  (B J - (Q X).comp (B J)).comp (L.S.comp (restore L.P))

def innerMap (J : Slab L) := √(5/6) • (J.inside.comp (restore L.P))

theorem aux_form (J : Slab L) {ρ : ℝ} (hρ : 0 < ρ) {u : H} (hu : u ∈ J.support)
    (hx : attenuate L.P u ∈ X) (hs : ∀ z ∈ X, restore L.P z ∈ J.support) :
    ‖B J (L.S u)‖^2 ≤ 2 * form L ρ (attenuate L.P u) (aux X J u) - ‖aux X J u‖^2 +
      ‖errorMap X J (attenuate L.P u)‖^2 := by
  have h1 : ⟪L.S (restore L.P (aux X J u)),L.S u⟫ = ‖aux X J u‖^2 := by
    have hv : aux X J u ∈ X := Q_mem X _
    rw [B_adj J (hs _ hv), ← Q_inner X hv (B J (L.S u))]
    exact real_inner_self_eq_norm_sq _
  have h2 : ⟪attenuate L.P u,aux X J u⟫ = ‖L.S u‖^2 := by
    change ⟪attenuate L.P u,Q X (B J (L.S u))⟫ = _
    rw [Q_inner X hx, ← B_adj J (by rwa [restore_attenuate]),restore_attenuate,
      real_inner_self_eq_norm_sq]
  rw [form_apply,restore_attenuate,real_inner_comm _ (L.S u),h1,h2]
  simp only [errorMap, LinearMap.comp_apply, LinearMap.sub_apply,restore_attenuate,
    aux]
  linarith only [Q_sq X (B J (L.S u)),mul_nonneg hρ.le (sq_nonneg ‖L.S u‖)]

end Stacks.Kinetic
