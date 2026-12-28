-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Drum.Proofs.AxialGrid

@[expose] public section
open Drum Drum.Axial Real
open scoped RealInnerProductSpace
noncomputable section
namespace Stacks.Grid

variable {V H : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {n : ℕ} {L : Free H} {h : ℝ}

def sharpAction (h : ℝ) (J : Slab L) (x y : H) : ℝ :=
  (‖y - x‖^2 - (1/2 : ℝ) * ‖L.P.M (y - x)‖^2) / h -
    h * (‖L.F (mid x y)‖^2 - (5/3 : ℝ) * ‖J.CM (mid x y)‖^2)

def sharpSpeed (J : Slab L) : ℝ :=
  J.tr + J.cross + 5/2 * (J.minus - J.cross)

def sharpPrice (J : Slab L) : ℝ :=
  sharpSpeed J + 5 * π / (3 * √2) * J.plus

/-- Phase estimate on the retained trial space, before charging for its codimension. -/
def SharpPhase : Prop :=
  ∀ {V H : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n : ℕ} {L : Free H} {h : ℝ}, 0 < h →
    ∀ (J : Fin n → Slab L) (x : Fin (n+1) → V →ₗ[ℝ] H),
    x 0 = 0 → x (Fin.last n) = 0 →
    (∀ i v, x i.castSucc v ∈ (J i).support ∧ x i.succ v ∈ (J i).support) →
    (∀ v : V, v ≠ 0 →
      (∑ i, sharpAction h (J i) (x i.castSucc v) (x i.succ v)) < 0) →
    π * Module.finrank ℝ V ≤ ∑ i, h * sharpSpeed (J i)

/-- A single restriction for all evaluations. Scaling the input by the inverse
square root of `r` normalizes the evaluation estimate in `many`. Scaling the
output weight then sets the squared cutoff to `1 / (2 * m)` in the original
norm, at a cost of `m / r` times the sum of the frame bounds with weight `h`. -/
theorem weighted_many {G Y : Type} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (A : V →ₗ[ℝ] G) (C : Fin n → V →ₗ[ℝ] H) (B : Fin n → V →ₗ[ℝ] Y)
    (hh : 0 < h) {r m : ℝ} (hr : 0 < r) (hm : 0 < m)
    (p : Fin n → ℝ) (hp : ∀ i, FrameBound (C i) (B i) (p i))
    (he : ∀ i v, 2 * r * ‖C i v‖^2 ≤ ‖A v‖^2) :
    ∃ W : Submodule ℝ V,
      (Module.finrank ℝ V : ℝ) ≤ Module.finrank ℝ W + m / r * ∑ i, h * p i ∧
      ∀ v ∈ W, m * (∑ i, h * ‖B i v‖^2) ≤ 1/2 * ‖A v‖^2 := by
  let A' := (√r)⁻¹ • A
  let h' := 8/9 * m / r * h
  have ha (v : V) : ‖A' v‖^2 = ‖A v‖^2 / r := by
    rw [show A' v = (√r)⁻¹ • A v from rfl, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, inv_pow, Real.sq_sqrt hr.le, div_eq_inv_mul]
  have he' (i : Fin n) (v : V) : 2 * ‖C i v‖^2 ≤ ‖A' v‖^2 := by
    rw [ha, le_div_iff₀ hr]
    linarith only [he i v]
  obtain ⟨W, hdim, hw⟩ := many A' C B (show 0 < h' by unfold h'; positivity) p hp he'
  refine ⟨W, hdim.trans_eq ?_, fun v hv => ?_⟩
  · rw [Finset.mul_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold h'
    ring
  · have bound := hw v hv
    have scale : (∑ i, h' * ‖B i v‖^2) = 8/9 * m / r * ∑ i, h * ‖B i v‖^2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
    rw [scale, ha] at bound
    field_simp at bound
    linarith only [bound]

variable {J : Fin n → Slab L} (g : Drum.Axial.Grid V H h J)

/-- Half the squared input norm is the exterior energy charged in the restriction. -/
def input :=
  bundle (stack fun i => (√h)⁻¹ • (L.P.M.comp (g.dx i)))
    (stack fun i => (√h * √2) • (g.D.comp (g.u i)))

theorem input_norm (hh : 0 < h) (v : V) :
    ‖input g v‖^2 = ∑ i : Fin n,
      (‖L.P.M (g.dx i v)‖^2 / h + h * (2 * ‖g.D (g.u i v)‖^2)) := by
  rw [input, norm_bundle, norm_stack, norm_stack, Finset.sum_add_distrib]
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, inv_pow, Real.sq_sqrt hh.le, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
    div_eq_inv_mul, mul_assoc]

/-- Both crossings of a node contribute, and the second input component
gives the additional factor of `√2` in the variation bound. -/
theorem evaluation (hh : 0 < h) (v : V) (k : Fin (n+1)) :
    2 * √2 * ‖g.N (g.x k v)‖^2 ≤ ‖input g v‖^2 := by
  let a := fun i => √2 * ‖g.N (g.x i v)‖^2
  rw [mul_assoc, input_norm g hh]
  refine (two_crossings a (by simp [a, g.first]) (by simp [a, g.last]) k).trans ?_
  refine Finset.sum_le_sum fun i _ => ?_
  unfold a
  rw [← mul_sub, g.quarter, mul_left_comm (√2) (2:ℝ)]
  have hi := two_inner hh (L.P.M (g.dx i v)) (√2 • g.D (g.u i v))
  rw [real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at hi
  exact hi

theorem middle (hh : 0 < h) (i : Fin n) (v : V) :
    2 * √2 * ‖g.N (g.u i v)‖^2 ≤ ‖input g v‖^2 := by
  rw [Drum.Axial.Grid.u, center_apply, ← map_mid]
  have hm := norm_mid (g.N (g.x i.castSucc v)) (g.N (g.x i.succ v))
  linarith only [mul_le_mul_of_nonneg_left hm (Real.sqrt_nonneg 2),
    evaluation g hh v i.castSucc, evaluation g hh v i.succ]

theorem change_form (hh : 0 < h) (v : V) :
    (∑ i, sharpAction h (J i) (g.x i.castSucc v) (g.x i.succ v)) =
      g.q v - 1/2 * ‖input g v‖^2 + 5/3 * (∑ i, h * ‖(J i).CM (g.u i v)‖^2) := by
  rw [input_norm g hh, Drum.Axial.Grid.q, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [sharpAction, Drum.Axial.Grid.dx, Drum.Axial.Grid.u, center_apply,
    LinearMap.sub_apply, g.high_eq]
  ring

/-- The squared cutoff is `3/10` for `input`, or `3/5` for the input divided
by `√2`. The exterior frame bounds are those of the original grid. -/
theorem restriction (hh : 0 < h) :
    ∃ W : Submodule ℝ V,
      (Module.finrank ℝ V : ℝ) ≤ Module.finrank ℝ W + 5 / (3 * √2) * ∑ i, h * (J i).plus ∧
      ∀ v ∈ W, 5/3 * (∑ i, h * ‖(J i).CM (g.u i v)‖^2) ≤ 1/2 * ‖input g v‖^2 := by
  rw [show (5:ℝ) / (3 * √2) = 5/3 / √2 by ring]
  exact weighted_many (input g) (fun i => g.N.comp (g.u i))
    (fun i => (J i).CM.comp (g.u i)) hh (r := √2) (m := 5/3) (by positivity)
    (by norm_num) (fun i => (J i).plus) g.exterior (middle g hh)

theorem reduced (hh : 0 < h) (hq : ∀ v : V, v ≠ 0 → g.q v < 0) :
    ∃ W : Submodule ℝ V,
      (Module.finrank ℝ V : ℝ) ≤ Module.finrank ℝ W + 5 / (3 * √2) * ∑ i, h * (J i).plus ∧
      ∀ v : W, v ≠ 0 →
        (∑ i, sharpAction h (J i) (g.x i.castSucc v) (g.x i.succ v)) < 0 := by
  obtain ⟨W, hdim, hw⟩ := restriction g hh
  refine ⟨W, hdim, fun v hv => ?_⟩
  have hn : (v : V) ≠ 0 := fun hz => hv (Subtype.ext hz)
  rw [change_form g hh]
  linarith only [hw v v.property, hq v hn]

/-- Charge the discarded dimensions once and apply the phase estimate to
the original node maps restricted to the retained subspace. -/
theorem count (phase : SharpPhase) (hh : 0 < h) (hq : ∀ v : V, v ≠ 0 → g.q v < 0) :
    π * Module.finrank ℝ V ≤ ∑ i, h * sharpPrice (J i) := by
  obtain ⟨W, hdim, hw⟩ := reduced g hh hq
  let y := fun i => (g.x i).comp W.subtype
  have hy := phase hh J y (by simp [y, g.first]) (by simp [y, g.last])
    (fun i v => g.supp i v) hw
  calc
    _ ≤ (∑ i, h * sharpSpeed (J i)) + π * (5 / (3 * √2) * ∑ i, h * (J i).plus) := by
      linarith only [hy, mul_le_mul_of_nonneg_left hdim Real.pi_pos.le]
    _ = _ := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold sharpPrice
      ring

end Stacks.Grid
end
