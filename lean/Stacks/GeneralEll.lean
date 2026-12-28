-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.GeneralLine

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Metric
open scoped RealInnerProductSpace ContDiff
namespace Stacks.Billiard
variable {d : ℕ} {D : Set (Euc d)} {x v w : Euc d} {t : ℝ}

def ell (T : Shape d) (a : Euc d) := {z : Euc d | ‖a + T z‖ < 1}

variable {T : Shape d} {a : Euc d} {p : State d} {X V : ℝ → Euc d} {r s : ℝ}

theorem ell_normal (hx : ‖a + T x‖ = 1) :
    Conormal (ell T a) x (normal T (a + T x)) := by
  let f := fun z => (2:ℝ)⁻¹ * (‖a + T z‖^2-1)
  refine ⟨f,by simp [f,hx],?_,normal_nonzero hx,Eventually.of_forall fun z => ?_⟩
  · have hd := (((T.toContinuousLinearMap.hasFDerivAt (x := x)).const_add a).norm_sq.sub_const
      (1:ℝ)).const_mul ((2:ℝ)⁻¹)
    refine hd.congr_fderiv ?_
    ext v
    simp [normal,ContinuousLinearMap.adjoint_inner_left]
  · change ‖a + T z‖ < 1 ↔ (2:ℝ)⁻¹ * (‖a + T z‖^2-1) < 0
    constructor <;> intro he <;> nlinarith [norm_nonneg (a+T z)]

structure Begins (T : Shape d) (a : Euc d) (X V : ℝ → Euc d) (r : ℝ) (p : State d) : Prop where
  valid : Valid T p
  start : a + T (X r) = p.1
  right : ∀ᶠ u in 𝓝[>] r, Follows X V r (X r) p.2 u

theorem Begins.hits (b : Begins T a X V r p) (h : Track (ell T a) X V) :
    a + T (X (r+time T p)) = hit T p ∧
    (∀ᶠ u in 𝓝[<] (r+time T p),
      X u = X (r+time T p) + (u-(r+time T p)) • p.2 ∧ V u = p.2) := by
  have hi (t) (ht : t ∈ Ioo r (r+time T p)) : X r + (t-r) • p.2 ∈ ell T a := by
    change ‖a+T (X r + (t-r) • p.2)‖ < 1
    rw [map_add,map_smul,← add_assoc,b.start,b.valid.side _ (sub_pos.mpr ht.1)]
    linarith [ht.2]
  obtain ⟨he,hv⟩ := h.segment (lt_add_of_pos_right r b.valid.travel) hi b.right
  refine ⟨?_,hv⟩
  rw [he,add_sub_cancel_left,map_add,map_smul,← add_assoc,b.start,hit]

theorem Begins.advance (b : Begins T a X V r p) (h : Track (ell T a) X V) :
    Begins T a X V (r+time T p) (bounce T p) := by
  obtain ⟨he,hv⟩ := b.hits h
  refine ⟨b.valid.advance,he,?_⟩
  have hn : Conormal (ell T a) (X (r+time T p)) (normal T (hit T p)) := by
    have hx := ell_normal (he ▸ b.valid.wall : ‖a + T (X (r+time T p))‖ = 1)
    rwa [he] at hx
  have ht : ⟪normal T (hit T p),p.2⟫ ≠ 0 := by
    rw [normal,ContinuousLinearMap.adjoint_inner_left]
    exact b.valid.at_hit.trans_ne (Real.sqrt_pos.mpr b.valid.discriminant).ne'
  rw [← b.valid.reflected_eq]
  exact h.reflect _ _ _ hn ht hv

end Stacks.Billiard
