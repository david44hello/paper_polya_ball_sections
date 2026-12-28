-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.EllReturn

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real
open scoped RealInnerProductSpace
namespace Stacks.Billiard

variable {d : ℕ}
variable (T : Shape d) (p : State d)

variable {p T} {v x : Euc d}

theorem site_step (T : Shape d) (v x : Euc d) (n : ℕ) :
    site T v x (n+1) = bounce T (site T v x n) :=
  Function.iterate_succ_apply' _ _ _

namespace Valid
variable (h : Valid T p)
include h

theorem invariant : discr T (bounce T p) = discr T p := by
  have he : ‖(bounce T p).1‖ = 1 := h.wall
  rw [discr,h.outgoing,neg_sq,Real.sq_sqrt h.discriminant.le,he,one_pow,
    sub_self,zero_mul,add_zero]

theorem speed : ‖(bounce T p).2‖ = ‖p.2‖ := by
  have hn : ‖normal T (hit T p)‖ ≠ 0 := norm_ne_zero_iff.mpr (normal_nonzero h.wall)
  have he : ⟪p.2,normal T (hit T p)⟫ = Real.sqrt (discr T p) := by
    rw [real_inner_comm,normal,ContinuousLinearMap.adjoint_inner_left]
    exact h.at_hit
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  change ‖p.2 - impulse T p • normal T (hit T p)‖^2 = _
  rw [norm_sub_sq_real,real_inner_smul_right,he,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  unfold impulse
  field_simp
  ring

theorem duration : time T (bounce T p) = 2 * Real.sqrt (discr T p) / speed2 T (bounce T p) := by
  rw [time,h.invariant,h.outgoing,sub_neg_eq_add,two_mul]

end Valid

theorem conserved (hv : v ≠ 0) (hx : ‖x‖ < 1) (n : ℕ) :
    discr T (site T v x n) = discr T (x,v) ∧ ‖(site T v x n).2‖ = ‖v‖ := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    have h := valid_site (T := T) hv hx n
    rw [site_step,h.invariant,h.speed]
    exact ih

theorem minimum_time (T : Shape d) (hv : v ≠ 0) (hx : ‖x‖ < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, c ≤ time T (site T v x (n+1)) := by
  have hp := (valid_site (T := T) hv hx 0).discriminant
  change 0 < discr T (x,v) at hp
  let B := (‖T.toContinuousLinearMap‖ * ‖v‖)^2 + 1
  have hb : 0 < B := by unfold B;positivity
  refine ⟨2 * Real.sqrt (discr T (x,v)) / B,by positivity,fun n => ?_⟩
  have h := valid_site (T := T) hv hx n
  rw [site_step,h.duration,(conserved hv hx n).1]
  refine div_le_div_of_nonneg_left (by positivity) (speed_pos h.advance.1) ?_
  have he := T.toContinuousLinearMap.le_opNorm (bounce T (site T v x n)).2
  rw [h.speed,(conserved hv hx n).2] at he
  exact (pow_le_pow_left₀ (norm_nonneg _) he 2).trans (le_add_of_nonneg_right zero_le_one)

/-- The sum starts after the first hit. Thus even a very short first
flight does not affect exclusion of accumulation in bounded time. -/
theorem no_accumulation (T : Shape d) (hv : v ≠ 0) (hx : ‖x‖ < 1) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, time T (site T v x (n+1))) atTop atTop := by
  obtain ⟨c,hc,h⟩ := minimum_time T hv hx
  apply tendsto_atTop_mono _ (tendsto_natCast_atTop_atTop.atTop_mul_const hc)
  intro N
  have hs := Finset.sum_le_sum (s := Finset.range N) fun n _ => h n
  simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using hs

end Stacks.Billiard
