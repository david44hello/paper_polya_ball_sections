-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.MicroPrinciples

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Packets Stacks.Billiard Metric
open scoped ContDiff RealInnerProductSpace FourierTransform
namespace Stacks.Micro
variable {d : ℕ} {E : Set (Euc d)} {r : ℝ}

/-- Data of a normalized generalized bicharacteristic in the Euclidean
metric. X is continuous and V is filled by the outgoing value at each
transverse hit. At every other time the derivatives are taken on the
complement of the transverse hits. -/
structure Orbit (E : Set (Euc d)) (B : Set ℝ) (X V : ℝ → Euc d) : Prop where
  continuous : Continuous X
  speed : ∀ s, ‖V s‖ = 1
  regular : ∀ s ∉ B, HasDerivWithinAt X (V s) Bᶜ s ∧
    (∃ a, HasDerivWithinAt V a Bᶜ s ∧
      (a = 0 ∨ (X s ∈ frontier E ∧ ∃ n : Euc d, Conormal E (X s) n ∧ ∃ c : ℝ, a = c • n))) ∧
    ∀ n, Conormal E (X s) n → ⟪n,V s⟫ = 0
  broken : ∀ s ∈ B, X s ∈ frontier E ∧
    (∀ᶠ t in 𝓝[≠] s, X t ∈ E) ∧
    (∃ n, Conormal E (X s) n) ∧
    Tendsto V (𝓝[>] s) (𝓝 (V s)) ∧
    ∃ u, Tendsto V (𝓝[<] s) (𝓝 u) ∧
      ∀ n, Conormal E (X s) n → V s = reflected n u

/-- A closed upper relation for the two spatial momenta.
At wall endpoints it may include both lifts. -/
def WithRays (E : Set (Euc d)) (Γ : Travel d) :=
  IsClosed Γ ∧ ∀ x ∈ E, ∀ y ∈ E, ∀ v w : Euc d, ∀ t : ℝ, 0 < t →
    (x,y,v,w,t) ∈ Γ → ∃ (B : Set ℝ) (X V : ℝ → Euc d), Orbit E B X V ∧
      X 0 = x ∧ V 0 = v ∧ X t = y ∧ V t = w

def Transit (Γ : Travel d) (y p x u : Euc d) (s : ℝ) :=
  (0 ≤ s ∧ (y,x,p,u,s) ∈ Γ) ∨ (s ≤ 0 ∧ (x,y,u,p,-s) ∈ Γ)

/-- Normalized form of the generalized bicharacteristic support theorem.
The hypothesis on the intermediate positions restricts the assertion
to the region where the tested equation is homogeneous. -/
def Propagates (d : ℕ) :=
  ∀ E : Set (Euc d), Stretch.Smooth E → ∃ Γ : Travel d, WithRays E Γ ∧
    ∀ R : ℝ, 0 < R → ∀ (μ : Measure (Phase d)) (ν : Measure (Impact d)),
      Flux E R μ ν → ∀ (t : ℝ) (y p : Euc d) (τ : ℝ),
        ((t,y,p),τ) ∈ μ.support → ‖p‖ = 1 → ‖y‖ < R →
        ∃ (B : Set ℝ) (X V : ℝ → Euc d), Orbit E B X V ∧ X 0 = y ∧
          ∀ s : ℝ, (∀ σ ∈ uIcc (0:ℝ) s, ‖X σ‖ < R) →
            ((t-τ*s,X s,V s),τ) ∈ μ.support ∧ Transit Γ y p (X s) (V s) s

end Stacks.Micro
