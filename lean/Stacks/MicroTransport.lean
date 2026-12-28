-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.MicroSupport

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Packets Stacks.FreeWave Metric
open scoped ContDiff RealInnerProductSpace FourierTransform
namespace Stacks.Micro
variable {d : ℕ} {D : Set (Euc d)} {k : ℝ} (S : Patch.Spectrum D k)
    {v : Euc d → ℝ} {w : Euc d} {A : ℝ}

open Stacks.Short Stacks.Polytope Stacks.Billiard
variable {U : ℕ → Set (Euc d)} {q R : ℕ → ℝ}
    (T : ∀ j, Patch.Spectrum (U j) (q j))

variable {g : ℕ → ℝ → Euc d → ℂ} {Z : Front d} {a b : ℝ}

/-- A phase relation in physical time, with the two endpoint momenta. -/
abbrev Travel (d : ℕ) := Set (Euc d × Euc d × Euc d × Euc d × ℝ)
variable {Γ : Travel d}

def same (Γ : Travel d) (a b : ℝ) : Connections d :=
  {p | ∃ t ∈ Icc a b, (p.1,p.2.1,p.2.2.val,p.2.2.val,t) ∈ Γ}

theorem same_closed (hc : IsClosed Γ) (a b : ℝ) : IsClosed (same Γ a b) := by
  let F := fun p : (Euc d × Euc d × Direction d) × Icc a b =>
    (p.1.1,p.1.2.1,p.1.2.2.val,p.1.2.2.val,p.2.val)
  have hF : Continuous F := by unfold F;fun_prop
  have he : same Γ a b = Prod.fst '' (F ⁻¹' Γ) := by
    ext p
    constructor
    · rintro ⟨t,ht,he⟩
      exact ⟨(p,⟨t,ht⟩),he,rfl⟩
    rintro ⟨⟨p,t⟩,ht,rfl⟩
    exact ⟨t.val,t.property,ht⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ (hc.preimage hF)

/-- At a point of unit spatial momentum, propagation in either
temporal frequency reaches the initial slice along a unit speed path. -/
def FollowsRelation (Z : Front d) (Γ : Travel d) :=
  ∀ (t : ℝ) (y p : Euc d), (t,y,p) ∈ Z → ‖p‖ = 1 → ∃ x u : Euc d,
    (0,x,u) ∈ Z ∧ ((x,y,u,p,|t|) ∈ Γ ∨ (y,x,p,u,|t|) ∈ Γ)

structure Geometry (D : Set (Euc d)) (Γ : Travel d) : Prop where
  closed : IsClosed Γ
  tracks : ∀ x ∈ D, ∀ y ∈ D, ∀ v w : Euc d, ∀ t : ℝ, 0 < t →
    (x,y,v,w,t) ∈ Γ → ∃ X V : ℝ → Euc d, Track D X V ∧ X 0 = x ∧ V 0 = v ∧ X t = y ∧ V t = w

/-- A propagation input for arbitrary finite-band initial displacement
and zero initial velocity. No test function or nonreturn assumption occurs. -/
def Carries (T : ∀ j, Patch.Spectrum (U j) (q j)) (Γ : Travel d) :=
  ∀ R : ℕ → ℝ, Tendsto R atTop atTop → ∀ g, InBand T R g →
    ∃ (ψ : ℕ → ℕ) (Z : Front d), StrictMono ψ ∧
      Detects (g ∘ ψ) (R ∘ ψ) Z ∧ FollowsRelation Z Γ

theorem Detects.exit (h : Detects (shifted T R v w) R Z) (hZ : FollowsRelation Z Γ)
    (H : LocalWalls U D) (hv : v ∈ testFunctions D) {dir : Direction d} (hw : w = dir.val)
    (hr : Tendsto R atTop atTop) (hmiss : ∀ x ∈ tsupport v, ∀ y ∈ tsupport v,
      (x,y,dir) ∉ same Γ a b) :
    dissipates (shifted T R v w) R v w a b := by
  subst w
  have hu : ‖dir.val‖ = 1 := mem_sphere_zero_iff_norm.mp dir.property
  apply h.scan v ⟨hv.1,hv.2.1,subset_univ _⟩
  intro t ht y hy hz
  obtain ⟨x,u,hx,he⟩ := hZ t y _ hz hu
  obtain ⟨hi,rfl⟩ := h.initial T H hv hu hr hx
  rcases he with he|he
  · exact hmiss x hi y hy ⟨|t|,ht,he⟩
  exact hmiss y hy x hi ⟨|t|,ht,he⟩

end Stacks.Micro
