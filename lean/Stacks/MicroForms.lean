-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.MicroPlancherel

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Packets Stacks.Billiard Metric
open scoped ContDiff RealInnerProductSpace FourierTransform
namespace Stacks.Micro
variable {d : ℕ} {E : Set (Euc d)} {r C : ℝ}
    {A R : ℕ → ℝ} {μ : Measure (Phase d)} {ν : Measure (Impact d)}
    {P Q : ℕ → (ℝ → ℝ) → ℝ → ℝ}
    {F : MovingFrame d} {g q : ℕ → ℝ → Euc d → ℂ} {φ : ℕ → ℕ}

variable {σ : Measure (Point d)} {ψ : ℝ → ℝ} {β : Euc d → ℝ} {f : Point d → ℝ}

/-- The product-symbol test using the spatial Fourier multiplier. -/
def BandForm (g : ℕ → ℝ → Euc d → ℂ) (R : ℕ → ℝ) (σ : Measure (Point d))
    (ψ : ℝ → ℝ) (β : Euc d → ℝ) (f : Point d → ℝ) :=
  ∃ b : ℕ → ℝ → ℝ,
    (∀ᶠ j in atTop, ∀ t, Multiplier (2*π*R j)⁻¹ β (g j t) (b j t)) ∧
    Accounts σ f (fun j t => ψ t * b j t)

theorem BandForm.read (h : BandForm g R σ ψ β f) (hb : Weight β) :
    (∀ᶠ j in atTop, ∀ t, Integrable (fun p => β ((R j)⁻¹ • p) * ‖𝓕 (g j t) p‖^2)) ∧
    Accounts σ f (fun j t => ψ t * readBand (g j t) (R j) β) := by
  obtain ⟨b,hh,hi,hb',ht⟩ := h
  have he : ∀ᶠ j in atTop, (fun t => ψ t * b j t) =
      fun t => ψ t * readBand (g j t) (R j) β := by
    filter_upwards [hh] with j hj
    exact funext fun t => congrArg (ψ t * ·) ((hj t).form hb).2
  refine ⟨hh.mono fun j hj t => ((hj t).form hb).1,hi,?_,ht.congr' ?_⟩
  · filter_upwards [hb',he] with j hj h'
    rw [← h']
    exact hj
  filter_upwards [he] with j hj
  exact congrArg (fun u : ℝ → ℝ => ∫ t, u t) hj

structure ProductTests (g : ℕ → ℝ → Euc d → ℂ) (R : ℕ → ℝ)
    (σ : Measure (Point d)) : Prop where
  space : ∀ᶠ j in atTop, ∀ t, Integrable (g j t) ∧ MemLp (g j t) 2
  position : ∀ ψ : ℝ → ℝ, Weight ψ → ∀ χ : Euc d → ℝ, Weight χ →
    Accounts σ (fun z => ψ z.1 * χ z.2.1) (fun j t => ψ t * readPosition (g j t) χ)
  frequency : ∀ ψ : ℝ → ℝ, Weight ψ → ∀ β : Euc d → ℝ, Weight β →
    ∀ v : Euc d → ℝ, v = 1 ∨ v ∈ testFunctions univ →
      BandForm (fun j t x => (v x:ℂ) * g j t x) R σ ψ β
        (fun z => ψ z.1 * β z.2.2 * v z.2.1 ^ 2)

theorem ProductTests.measured (h : ProductTests g R σ) : Measured g R σ := by
  refine ⟨h.space.mono fun j hj t => spatial_norms (hj t).1 (hj t).2,h.position,?_,?_⟩
  · intro ψ hp β hb
    simpa only [Pi.one_apply,Complex.ofReal_one,one_mul,one_pow,mul_one] using
      ((h.frequency ψ hp β hb 1 (.inl rfl)).read hb).2
  intro ψ hp β hb v hv
  exact (h.frequency ψ hp β hb v (.inr hv)).read hb

end Stacks.Micro
