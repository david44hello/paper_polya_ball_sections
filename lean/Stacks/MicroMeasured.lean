-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.MicroCompact

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Packets Metric
open scoped ContDiff RealInnerProductSpace FourierTransform
namespace Stacks.Micro
variable {d : ℕ} {K : Set (Euc d)} {w : Euc d} {a b : ℝ} {R : ℕ → ℝ}
    {g : ℕ → ℝ → Euc d → ℂ} {v : Euc d → ℝ}

abbrev Point (d : ℕ) := ℝ × Euc d × Euc d
variable {μ : Measure (Point d)}

def Weight {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (f : X → ℝ) :=
  ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ ∀ x, f x ∈ Icc (0:ℝ) 1

def Accounts (μ : Measure (Point d)) (F : Point d → ℝ) (f : ℕ → ℝ → ℝ) :=
  Integrable F μ ∧ (∀ᶠ j in atTop, Integrable (f j)) ∧
    Tendsto (fun j => ∫ t, f j t) atTop (𝓝 (∫ z, F z ∂μ))

def readPosition (u : Euc d → ℂ) (χ : Euc d → ℝ) := ∫ x, χ x * ‖u x‖^2

def readBand (u : Euc d → ℂ) (l : ℝ) (β : Euc d → ℝ) :=
  ∫ ξ, β (l⁻¹ • ξ) * ‖𝓕 u ξ‖^2

/-- Three quadratic tests on the space-time semiclassical measure
after projecting out the temporal momentum. -/
structure Measured (g : ℕ → ℝ → Euc d → ℂ) (R : ℕ → ℝ) (μ : Measure (Point d)) : Prop where
  norms : ∀ᶠ j in atTop, ∀ t, Integrable (fun x => ‖g j t x‖^2) ∧
    Integrable (fun ξ => ‖𝓕 (g j t) ξ‖^2)
  position : ∀ ψ : ℝ → ℝ, Weight ψ → ∀ χ : Euc d → ℝ, Weight χ →
    Accounts μ (fun z => ψ z.1 * χ z.2.1) (fun j t => ψ t * readPosition (g j t) χ)
  momentum : ∀ ψ : ℝ → ℝ, Weight ψ → ∀ β : Euc d → ℝ, Weight β →
    Accounts μ (fun z => ψ z.1 * β z.2.2) (fun j t => ψ t * readBand (g j t) (R j) β)
  localize : ∀ ψ : ℝ → ℝ, Weight ψ → ∀ β : Euc d → ℝ, Weight β →
    ∀ v ∈ testFunctions (univ : Set (Euc d)),
      (∀ᶠ j in atTop, ∀ t, Integrable (fun ξ => β ((R j)⁻¹ • ξ) * ‖probe v (g j t) ξ‖^2)) ∧
      Accounts μ (fun z => ψ z.1 * β z.2.2 * v z.2.1 ^ 2)
        (fun j t => ψ t * readBand (fun x => (v x:ℂ)*g j t x) (R j) β)

theorem make_weight {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {K U : Set X} (hk : IsCompact K) (ho : IsOpen U) (h : K ⊆ U) :
    ∃ f : X → ℝ, Weight f ∧ (∀ x ∈ K, f x = 1) ∧ tsupport f ⊆ U := by
  obtain ⟨V,hV,h₁,h₂,hc⟩ := exists_open_between_and_isCompact_closure hk ho h
  obtain ⟨f,hf,hb,hs,he⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) hV hk.isClosed h₁
  have ht : tsupport f = closure V := by rw [tsupport,hs]
  refine ⟨f,⟨hf,?_,fun x => hb (mem_range_self x)⟩,fun x => (he x).mp,ht.le.trans h₂⟩
  rwa [HasCompactSupport,ht]

end Stacks.Micro
