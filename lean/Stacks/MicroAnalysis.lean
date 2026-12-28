-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.MicroTraceLaw

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Packets Stacks.Billiard Metric
open scoped ContDiff RealInnerProductSpace FourierTransform
namespace Stacks.Micro
variable {d : ℕ} {E : Set (Euc d)} {r C : ℝ}
    {A R : ℕ → ℝ} {μ : Measure (Phase d)} {ν : Measure (Impact d)}
    {P Q : ℕ → (ℝ → ℝ) → ℝ → ℝ}
    {F : MovingFrame d} {g q : ℕ → ℝ → Euc d → ℂ} {φ : ℕ → ℕ}

/-- Semiclassical measure inputs for forced Dirichlet waves on one
fixed compact manifold. See Burq, Dehman and Le Rousseau I, §5,
Theorem 6.1, (6.9)–(6.10) and (7.8). The support assumptions of
Theorem 6.1 are premises of Defect.transport. -/
def DirichletMeasures (d : ℕ) :=
  ∀ E : Set (Euc d), Stretch.Smooth E →
    ∀ (r : ℝ), 0 < r → ∀ F : MovingFrame d, ApproachesFlat F →
    ∀ R : ℕ → ℝ, Tendsto R atTop atTop →
    ∀ C : ℝ, 0 ≤ C → ∀ (g q w : ℕ → ℝ → Euc d → ℂ) (P Q : ℕ → (ℝ → ℝ) → ℝ → ℝ),
      HasTrace F E r C R g q w P Q →
    ∃ (φ : ℕ → ℕ) (μ ρ : Measure (Phase d)) (ν : Measure (Impact d))
        (mix : (Phase d → ℝ) → ℝ),
      StrictMono φ ∧ Hermitian E (R ∘ φ) (pull F g ∘ φ) (pull F q ∘ φ) μ mix ∧
        ProductTests (pull F g ∘ φ) (R ∘ φ) (μ.map Prod.fst) ∧
        JumpFormula E F R g q w φ ∧ Defect E μ ρ ν (Q ∘ φ) mix

theorem DirichletMeasures.measures (h : DirichletMeasures d) (ht : GraphTrace d) :
    BoundaryMeasures d := by
  intro E hE r hr F hF R hR C hC g q P he
  have hu := he.controlled hR
  obtain ⟨w,Q,hw⟩ := ht.apply hE hF hu.solutions
  obtain ⟨φ,μ,ρ,ν,m,hφ,hm,hp,hj,hd⟩ := h E hE r hr F hF R hR C hC g q w P Q hw
  have hs := (hj.principal hm).tests hφ hR hC hu
  exact ⟨φ,μ,ν,m,hφ,hp.measured,hd.measuredTrace hs he hR hC hw.observed hφ,
    hm.mixed.localize hφ⟩

open Stacks.Short

theorem dirichlet_models (hd : 2 ≤ d) (iv : LocalDirichlet d)
    (hp : LocalSlices d) (hm : FrozenLaw d) (ht : GraphTrace d)
    (h₁ : DirichletMeasures d) (h₂ : Propagates d) : Stretch.ModelEstimates d :=
  boundary_models hd iv hp hm (h₁.measures ht) h₂

end Stacks.Micro
