-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PolytopeReturns
public import Stacks.PatchWindows

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Stacks.Polytope
open scoped RealInnerProductSpace

namespace Stacks.Billiard
variable {d : ℕ}

/-- At a smooth hit the change of velocity is in the normal line.
This formulation also permits arbitrary scalar impulses, so a conclusion
proved for this relation covers specular reflection. -/
inductive Travels (T : Bounded.Op d) (a : Euc d) (f : Euc d → ℝ) :
    Euc d → Euc d → ℝ → Euc d → Prop where
  | free {x v : Euc d} {t : ℝ} (ht : 0 ≤ t) : Travels T a f x v t (x+t • v)
  | bounce {x v z e : Euc d} {t s c : ℝ} (ht : 0 < t)
      (hn : ∀ u, ⟪e,u⟫ = fderiv ℝ f (a+T (x+t • v)) (T u))
      (rest : Travels T a f (x+t • v) (v-c • e) s z) : Travels T a f x v (t+s) z

variable {T : Bounded.Op d} {a x y v w : Euc d} {f : Euc d → ℝ} {t : ℝ}

theorem axial (hw : T w = 0) (h : Travels T a f x v t y) :
    ⟪y,w⟫ = ⟪x,w⟫ + t * ⟪v,w⟫ := by
  induction h with
  | free => rw [inner_add_left,real_inner_smul_left]
  | bounce ht hn rest ih =>
    have hh := hn w
    rw [hw,map_zero] at hh
    rw [ih,inner_sub_left,real_inner_smul_left,hh,inner_add_left,real_inner_smul_left]
    ring

theorem cylinder (a : Euc d) (f : Euc d → ℝ) (hw : T w = 0) (hn : w ≠ 0) :
    ∀ᵐ ω : Direction d ∂(volume : Measure (Euc d)).toSphere,
      ∀ (x : Euc d) (t : ℝ), 0 < t → ¬ Travels T a f x ω.val t x := by
  let L : Euc d →ₗ[ℝ] ℝ := (innerSL ℝ w).toLinearMap
  have hl : L ≠ 0 := by
    intro h
    have he : ⟪w,w⟫ = 0 := DFunLike.congr_fun h w
    exact hn (inner_self_eq_zero.mp he)
  have he := ae_iff.mpr (show (volume : Measure (Euc d)).toSphere
      {ω : Direction d | ¬ ¬ ∃ t : ℝ, 0 < t ∧ t * L ω.val = 0} = 0 from by
        simpa only [not_not] using axial_returns_null L hl)
  filter_upwards [he] with ω h x t ht hr
  have h₁ := axial hw hr
  rw [real_inner_comm w ω.val] at h₁
  exact h ⟨t,ht,(by change t * ⟪w,ω.val⟫ = 0;linarith)⟩

end Stacks.Billiard
