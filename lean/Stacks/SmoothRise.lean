-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.SmoothShift

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Packets
namespace Stacks.Edges.Band
variable (B : Band) {b T q : ℝ}

theorem rise_profile (s : ℝ) : Profile (B.rise s) B.R := by
  obtain ⟨b,hb,_,h⟩ := B.rise_guard s zero_lt_one
  have hc : Continuous (B.rise s) := (B.tail_cont.comp
    (continuous_id.sub continuous_const)).sub B.tail_cont
  have hr : Rapid (B.rise s) := by
    intro n
    refine (((B.guard_profile hb).rapid n).const_mul 2).mono'
      ((continuous_abs.pow _).mul hc).aestronglyMeasurable (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_abs,mul_left_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left (h x) (by positivity)
  refine ⟨hc,?_,hr⟩
  have hi : Integrable (B.rise s) := by simpa using hr 0
  have he : Limited B.K.ρ B.R := B.outside
  have hu := (B.K.integrable.comp_sub_right s).const_mul (-1:ℝ)
  refine (((he.translate s).const_mul (-1)).add he hu B.K.integrable).integrate B.pos.le
    hi (hu.add B.K.integrable) ?_
  intro x
  have h₁ := (B.tail_deriv (x-s)).comp x ((hasDerivAt_id' x).sub_const s)
  convert h₁.sub (B.tail_deriv x) using 1
  · rfl
  ring

theorem rise_short (s : ℝ) : Shortenable (B.rise s) B.R := by
  intro A hA
  obtain ⟨b,hb,ha,h⟩ := B.rise_guard s hA
  exact ⟨_,_,⟨B.rise_profile s,B.guard_profile hb,h⟩,ha⟩

theorem rise_eq (s q x : ℝ) :
    edges (B.rise s) q x = B.K.smooth 1 (q+s) x - B.K.smooth 1 q x := by
  simp only [edges,rise,Kernel.smooth,one_mul,sub_add_eq_sub_sub]
  ring

theorem rise_coeff (d : ℕ) (s : ℝ) :
    coefficient d (B.rise (-s)) = -coefficient d (B.rise s) := by
  simp only [coefficient,B.rise_mass,integral_neg,mul_neg]

end Stacks.Edges.Band
