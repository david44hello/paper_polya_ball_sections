-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.Core
public import Drum.Analysis

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real
open scoped RealInnerProductSpace
namespace Stacks.Billiard

variable {d : ℕ}
abbrev Shape (d : ℕ) := Euc d ≃L[ℝ] Euc d
abbrev State (d : ℕ) := Euc d × Euc d
variable (T : Shape d) (p : State d)

/-- Position is in ball coordinates, velocity in the original Euclidean
coordinates. Time advances the position by the transformed velocity. -/
def slope := ⟪p.1, T p.2⟫
def speed2 := ‖T p.2‖^2
def discr := slope T p ^ 2 + (1-‖p.1‖^2) * speed2 T p
def time := (Real.sqrt (discr T p) - slope T p) / speed2 T p
def hit := p.1 + time T p • T p.2
def normal (x : Euc d) := T.toContinuousLinearMap.adjoint x
def impulse := 2 * Real.sqrt (discr T p) / ‖normal T (hit T p)‖^2
def bounce : State d := (hit T p, p.2 - impulse T p • normal T (hit T p))

def Valid := p.2 ≠ 0 ∧ (‖p.1‖ < 1 ∨ (‖p.1‖ = 1 ∧ slope T p < 0))

variable {p T}

theorem normal_nonzero {x : Euc d} (hx : ‖x‖ = 1) : normal T x ≠ 0 := by
  intro h
  have he := T.toContinuousLinearMap.adjoint_inner_left (T.symm x) x
  rw [show T.toContinuousLinearMap.adjoint x = 0 from h,inner_zero_left,
    show T.toContinuousLinearMap (T.symm x) = x from T.apply_symm_apply _,real_inner_self_eq_norm_sq,hx] at he
  norm_num at he

theorem speed_pos (hv : p.2 ≠ 0) : 0 < speed2 T p :=
  sq_pos_of_ne_zero (norm_ne_zero_iff.mpr ((map_ne_zero_iff T T.injective).mpr hv))

namespace Valid
variable (h : Valid T p)
include h

theorem discriminant : 0 < discr T p := by
  have ht : 0 < speed2 T p := speed_pos h.1
  unfold discr
  rcases h.2 with h'|⟨h',hs⟩
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (by nlinarith [norm_nonneg p.1]) ht)
  rw [h',one_pow,sub_self,zero_mul,add_zero]
  exact sq_pos_of_ne_zero hs.ne

theorem travel : 0 < time T p := by
  have ht : 0 < speed2 T p := speed_pos h.1
  apply div_pos _ ht
  rw [sub_pos]
  rcases h.2 with h'|⟨_,hs⟩
  · have he : slope T p ^ 2 < discr T p :=
      lt_add_of_pos_right _ (mul_pos (by nlinarith [norm_nonneg p.1]) ht)
    exact (le_abs_self _).trans_lt (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) he)
  exact hs.trans_le (Real.sqrt_nonneg _)

theorem at_hit : ⟪hit T p, T p.2⟫ = Real.sqrt (discr T p) := by
  rw [hit,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
  change slope T p + time T p * speed2 T p = _
  rw [time,div_mul_cancel₀ _ (speed_pos h.1).ne']
  ring

theorem wall : ‖hit T p‖ = 1 := by
  have hp : 0 < speed2 T p := speed_pos h.1
  have he : time T p * speed2 T p = Real.sqrt (discr T p) - slope T p :=
    div_mul_cancel₀ _ hp.ne'
  have hh := Real.sq_sqrt h.discriminant.le
  have ht : ‖hit T p‖^2 = ‖p.1‖^2 + 2*time T p*slope T p + time T p^2*speed2 T p := by
    rw [hit,norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    unfold slope speed2
    ring
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [ht,one_pow]
  apply mul_right_cancel₀ hp.ne'
  calc
    _ = (time T p * speed2 T p + slope T p)^2 + ‖p.1‖^2 * speed2 T p - slope T p^2 := by ring
    _ = _ := by rw [he,sub_add_cancel,hh,discr];ring

theorem push : 0 < impulse T p :=
  div_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr h.discriminant))
    (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (normal_nonzero h.wall)))

theorem outgoing : slope T (bounce T p) = -Real.sqrt (discr T p) := by
  have hn : ‖normal T (hit T p)‖ ≠ 0 := norm_ne_zero_iff.mpr (normal_nonzero h.wall)
  change ⟪hit T p,T.toContinuousLinearMap (p.2 - impulse T p • normal T (hit T p))⟫ = _
  rw [← ContinuousLinearMap.adjoint_inner_left,inner_sub_right,real_inner_smul_right]
  change ⟪normal T (hit T p),p.2⟫ - impulse T p * ⟪normal T (hit T p),normal T (hit T p)⟫ = _
  rw [real_inner_self_eq_norm_sq,impulse,div_mul_cancel₀ _ (pow_ne_zero 2 hn)]
  rw [normal,ContinuousLinearMap.adjoint_inner_left]
  change ⟪hit T p,T p.2⟫ - _ = _
  rw [h.at_hit]
  ring

theorem advance : Valid T (bounce T p) := by
  have hn := h.outgoing.trans_lt (neg_neg_of_pos (Real.sqrt_pos.mpr h.discriminant))
  refine ⟨fun he => hn.ne ?_,Or.inr ⟨h.wall,hn⟩⟩
  rw [slope,he,map_zero,inner_zero_right]

end Valid
end Stacks.Billiard
