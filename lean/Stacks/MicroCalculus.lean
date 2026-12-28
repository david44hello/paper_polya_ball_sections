-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.MicroFullTrace

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Packets Stacks.Billiard Metric
open scoped ContDiff RealInnerProductSpace FourierTransform
namespace Stacks.Micro
variable {d : ℕ} {E : Set (Euc d)} {r C : ℝ}
    {A R : ℕ → ℝ} {μ : Measure (Phase d)} {ν : Measure (Impact d)}
    {P Q : ℕ → (ℝ → ℝ) → ℝ → ℝ}
    {F : MovingFrame d} {g q : ℕ → ℝ → Euc d → ℂ} {φ : ℕ → ℕ}

/-- Analytic inputs on one compact manifold. The spectral parameter
is A = 2πR. The boundary tests require temporal domination for ρ, supplied externally by the full Neumann measure.
Its outgoing lift on the closed nonelliptic part supplies ν. Each support point of ν must match one of ρ in time and temporal
frequency, with inwardness at nonzero temporal frequency. The transport identity requires the support hypotheses of Theorem 6.1
in Burq, Dehman and Le Rousseau I. -/
def BoundaryCalculus (d : ℕ) :=
  ∀ E : Set (Euc d), Stretch.Smooth E →
    ∀ (r : ℝ), 0 < r → ∀ F : MovingFrame d, ApproachesFlat F →
    ∀ R : ℕ → ℝ, Tendsto R atTop atTop →
    ∀ C : ℝ, 0 ≤ C → ∀ (g q : ℕ → ℝ → Euc d → ℂ) (P : ℕ → (ℝ → ℝ) → ℝ → ℝ),
      Solutions F E r C R g q P →
    ∃ (φ : ℕ → ℕ) (μ ρ : Measure (Phase d)) (ν : Measure (Impact d))
        (mix : (Phase d → ℝ) → ℝ) (Q : ℕ → (ℝ → ℝ) → ℝ → ℝ),
      StrictMono φ ∧ ProductTests (pull F g ∘ φ) (R ∘ φ) (μ.map Prod.fst) ∧
        PrincipalPairing μ (fun j => 2*π*R (φ j)) (q ∘ φ) ∧
        Defect E μ ρ ν (Q ∘ φ) mix ∧ MixedLimit F q φ mix ∧
        Readings F E r C R g q P Q

theorem BoundaryCalculus.measures (h : BoundaryCalculus d) : MeasuredInput d := by
  intro E hE r hr F hF R hR C hC g q P he
  obtain ⟨φ,μ,ρ,ν,m,Q,hφ,ht,hp,hw,hl,hs⟩ := h E hE r hr F hF R hR C hC g q P he.solutions
  have hz := hs.nonzero hR hC hφ he hw.boundary
  exact ⟨φ,μ,ν,m,Q,hφ,ht.measured,hw.weak (hp.tests hφ hR hC he) hz,hl,hs⟩

open Stacks.Short

theorem calculus_models (hd : 2 ≤ d) (iv : LocalDirichlet d)
    (hp : LocalSlices d) (hm : FrozenLaw d) (h₁ : BoundaryCalculus d) (h₂ : Propagates d) :
    Stretch.ModelEstimates d :=
  energy_models hd iv hp hm h₁.measures h₂

end Stacks.Micro
