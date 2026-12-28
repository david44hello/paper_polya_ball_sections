-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.MicroContinuity

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Packets Stacks.Billiard Metric
open scoped ContDiff RealInnerProductSpace FourierTransform
namespace Stacks.Micro
variable {d : ℕ} {E : Set (Euc d)} {r : ℝ}

variable {A : ℕ → ℝ} {μ : Measure (Phase d)} {ν : Measure (Impact d)}
    {P : ℕ → (ℝ → ℝ) → ℝ → ℝ}

variable {F : MovingFrame d} {C : ℝ} {R : ℕ → ℝ} {g q : ℕ → ℝ → Euc d → ℂ}
    {Q : ℕ → (ℝ → ℝ) → ℝ → ℝ}

/-- Physical and normal Fourier observations of the two real waves.
The same finite expansion is used for the field, source and both traces. -/
def Readings (F : MovingFrame d) (E : Set (Euc d)) (r C : ℝ) (R : ℕ → ℝ)
    (g q : ℕ → ℝ → Euc d → ℂ) (P Q : ℕ → (ℝ → ℝ) → ℝ → ℝ) :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ j in atTop,
    ∃ (W : Expansion (F.e j '' E) (r+2) (2*π*R j) C) (T : TracePair W M),
      g j = W.fieldAt ∧ q j = W.source ∧ P j = W.temporalMajorant ∧ Q j = T.power

theorem Readings.samples (h : Readings F E r C R g q P Q) (hr : Tendsto R atTop atTop)
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hi : ∀ ψ : ℝ → ℝ, Weight ψ → ∀ u b : ℝ, 0 < b → ∀ᶠ j in atTop,
      IntegrableOn (P j ψ) (ball u b)) :
    Samples (P ∘ φ) (Q ∘ φ) d (r+2) C := by
  obtain ⟨M,hm,he⟩ := h
  refine ⟨fun ψ hψ u b hb => hφ.tendsto_atTop.eventually (hi ψ hψ u b hb),M,hm,?_⟩
  filter_upwards [hφ.tendsto_atTop.eventually he,
    ((hr.comp hφ.tendsto_atTop).const_mul_atTop (by positivity : 0 < 2*π)).eventually_ge_atTop 1]
      with j hj hu
  obtain ⟨W,T,_,_,hp,hq⟩ := hj
  exact ⟨F.e (φ j) '' E,2*π*R (φ j),hu,W,T,hp,hq⟩

def WaveInputs (d : ℕ) :=
  ∀ E : Set (Euc d), Stretch.Smooth E →
    ∀ (r : ℝ), 0 < r → ∀ F : MovingFrame d, ApproachesFlat F →
    ∀ R : ℕ → ℝ, Tendsto R atTop atTop →
    ∀ C : ℝ, 0 ≤ C → ∀ (g q : ℕ → ℝ → Euc d → ℂ) (P : ℕ → (ℝ → ℝ) → ℝ → ℝ),
      Generates F E r C R g q P →
    ∃ (φ : ℕ → ℕ) (μ : Measure (Phase d)) (ν : Measure (Impact d))
        (mix : (Phase d → ℝ) → ℝ) (Q : ℕ → (ℝ → ℝ) → ℝ → ℝ),
      StrictMono φ ∧ Measured (pull F g ∘ φ) (R ∘ φ) (μ.map Prod.fst) ∧
        WeakData E μ ν (Q ∘ φ) mix ∧ MixedLimit F q φ mix ∧
        Readings F E r C R g q P Q

theorem WaveInputs.measures (h : WaveInputs d) : BoundaryMeasures d := by
  intro E hE r hr F hF R hR C hC g q P he
  obtain ⟨φ,μ,ν,m,Q,hφ,ht,hw,hl,hs⟩ := h E hE r hr F hF R hR C hC g q P he
  refine ⟨φ,μ,ν,m,hφ,ht,hw.fromSamples (hs.samples hR hφ ?_),hl.localize hφ⟩
  intro ψ hψ x b _
  filter_upwards [he] with j hj
  obtain ⟨W,_,_,hW⟩ := hj
  rw [hW]
  exact ((cont_majorant W hψ).continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
    ball_subset_closedBall

open Stacks.Short

theorem wave_models (hd : 2 ≤ d) (iv : LocalDirichlet d)
    (hp : LocalSlices d) (hm : FrozenLaw d) (h₁ : WaveInputs d) (h₂ : Propagates d) :
    Stretch.ModelEstimates d :=
  boundary_models hd iv hp hm h₁.measures h₂

end Stacks.Micro
