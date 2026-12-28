-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.FlightGeneric

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Stacks.Polytope Metric
open scoped RealInnerProductSpace
namespace Stacks.Packets
variable {d M : ℕ} {P : ℕ → Body d M} {c w : Euc d} {t T δ : ℝ}
    {F : ℕ → ℝ → Place d}

variable {Y : ℕ → Place d} {x u : Euc d} {i : ∀ j, Fin (P j).n}

variable {s : ℝ} {G : ℕ → ℝ → Place d}

variable {m : ℕ} {B : Mirrors d m} {U Z : Set (Euc d)} {l : Fin m}

variable {W : Planes d M} {D : Directions d M} {L : Stacks.Bounded.Op d}
    {a : Euc d} {r : ℝ}

def projected (L : Stacks.Bounded.Op d) (v : Euc d) (r : ℝ) :=
  r • (ContinuousLinearMap.adjoint L) v

theorem projected_pair (L : Stacks.Bounded.Op d) (v x : Euc d) (r : ℝ) :
    ⟪v,chartMap a L r x⟫ = ⟪v,a⟫ + ⟪projected L v r,x⟫ := by
  rw [chartMap,inner_add_right,projected,real_inner_smul_left,
    ContinuousLinearMap.adjoint_inner_left,map_smul,real_inner_smul_right]

theorem projected_ne (H : RegularRestrictions W D L a) (hr : 0 < r) {i : Fin M}
    (hx : ⟪W i,chartMap a L r x⟫ = 1) : projected L (W i) r ≠ 0 := by
  obtain ⟨v,hv⟩ := H.2.1 i (r • x) hx
  intro he
  have hd := (smul_eq_zero.mp he).resolve_left hr.ne'
  rw [← ContinuousLinearMap.adjoint_inner_left,hd,inner_zero_left] at hv
  exact hv rfl

theorem almost_off (H : RegularRestrictions W D L a) (hr : 0 < r) :
    ∀ᵐ x : Euc d, ∀ i, ⟪W i,chartMap a L r x⟫ ≠ 1 := by
  refine ae_all_iff.mpr fun i => ?_
  by_cases h : ∃ y, ⟪W i,chartMap a L r y⟫ = 1
  swap
  · exact .of_forall fun y hy => h ⟨y,hy⟩
  obtain ⟨y,hy⟩ := h
  let v := projected L (W i) r
  have hv : v ≠ 0 := projected_ne H hr hy
  let K := LinearMap.ker (innerₗ (Euc d) v)
  have hk : K ≠ ⊤ := by
    intro he
    have h : v ∈ K := by rw [he];trivial
    change ⟪v,v⟫ = 0 at h
    exact hv (inner_self_eq_zero.mp h)
  have hm : volume ((fun z => z + -y) ⁻¹' (K : Set (Euc d))) = 0 := by
    rw [measure_preimage_add_right,Measure.addHaar_submodule volume K hk]
  refine ae_iff.mpr (measure_mono_null ?_ hm)
  intro x hx
  change ⟪v,x + -y⟫ = 0
  rw [← sub_eq_add_neg,inner_sub_right,sub_eq_zero]
  have he := (not_not.mp hx).trans hy.symm
  rw [projected_pair,projected_pair] at he
  exact add_left_cancel he

def basisNormal (e v : Euc d) := if v = 0 then e else ‖v‖⁻¹ • v

theorem basis_norm {e : Euc d} (he : ‖e‖ = 1) (v : Euc d) : ‖basisNormal e v‖ = 1 := by
  unfold basisNormal
  split
  · exact he
  next hn =>
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]

def panels (W : Planes d M) (a : Euc d) (L : Stacks.Bounded.Op d) (r : ℝ)
    (e : Euc d) (he : ‖e‖ = 1) : Mirrors d M where
  normal i := basisNormal e (projected L (W i) r)
  offset i := (1 - ⟪W i,a⟫) / ‖projected L (W i) r‖
  unit i := basis_norm he _

theorem panel_hit {e : Euc d} (he : ‖e‖ = 1) {i : Fin M}
    (hn : projected L (W i) r ≠ 0) (hx : ⟪W i,chartMap a L r x⟫ = 1) :
    ⟪(panels W a L r e he).normal i,x⟫ = (panels W a L r e he).offset i := by
  rw [projected_pair] at hx
  simp only [panels,basisNormal,ite_eq_right hn,real_inner_smul_left,inv_mul_eq_div]
  rw [eq_sub_of_add_eq' hx]

theorem panel_side {e : Euc d} (he : ‖e‖ = 1) {i : Fin M}
    (hn : projected L (W i) r ≠ 0) (x : Euc d) :
    ⟪(panels W a L r e he).normal i,x⟫ < (panels W a L r e he).offset i ↔
      ⟪W i,chartMap a L r x⟫ < 1 := by
  simp only [panels,basisNormal,ite_eq_right hn,real_inner_smul_left,inv_mul_eq_div,
    div_lt_div_iff_of_pos_right (norm_pos_iff.mpr hn),projected_pair]
  constructor <;> intro <;> linarith

end Stacks.Packets
