-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.MicroVelocity

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Packets Stacks.Billiard Metric
open scoped ContDiff RealInnerProductSpace FourierTransform
namespace Stacks.Micro
variable {d : ℕ} {E : Set (Euc d)} {r : ℝ}

variable {A : ℕ → ℝ} {μ : Measure (Phase d)} {ν : Measure (Impact d)}
    {P : ℕ → (ℝ → ℝ) → ℝ → ℝ}

def Expansion.bounded {C A : ℝ} (W : Expansion E r A C) :=
  EnergyControl W.I W.L W.u W.f A C ∧ EnergyControl W.I W.L W.z W.h A C

def ControlledInput (F : MovingFrame d) (E : Set (Euc d)) (r C : ℝ) (R : ℕ → ℝ)
    (g q : ℕ → ℝ → Euc d → ℂ) (P : ℕ → (ℝ → ℝ) → ℝ → ℝ) :=
  ∀ᶠ j in atTop, ∃ W : Expansion (F.e j '' E) (r+2) (2*π*R j) C,
    g j = W.fieldAt ∧ q j = W.source ∧ P j = W.temporalMajorant ∧ W.bounded

theorem Generates.controlled {F : MovingFrame d} {C : ℝ} {R : ℕ → ℝ}
    {g q : ℕ → ℝ → Euc d → ℂ} (h : Generates F E r C R g q P) (hR : Tendsto R atTop atTop) :
    ControlledInput F E r C R g q P := by
  filter_upwards [h,(hR.const_mul_atTop (by positivity : 0 < 2*π)).eventually_ge_atTop 1]
    with j hj ha
  obtain ⟨W,hu,hq,hp⟩ := hj
  exact ⟨W,hu,hq,hp,W.realPart.control ha W.band,W.imagPart.control ha W.band⟩

def MeasuredInput (d : ℕ) :=
  ∀ E : Set (Euc d), Stretch.Smooth E →
    ∀ (r : ℝ), 0 < r → ∀ F : MovingFrame d, ApproachesFlat F →
    ∀ R : ℕ → ℝ, Tendsto R atTop atTop →
    ∀ C : ℝ, 0 ≤ C → ∀ (g q : ℕ → ℝ → Euc d → ℂ) (P : ℕ → (ℝ → ℝ) → ℝ → ℝ),
      ControlledInput F E r C R g q P →
    ∃ (φ : ℕ → ℕ) (μ : Measure (Phase d)) (ν : Measure (Impact d))
        (mix : (Phase d → ℝ) → ℝ) (Q : ℕ → (ℝ → ℝ) → ℝ → ℝ),
      StrictMono φ ∧ Measured (pull F g ∘ φ) (R ∘ φ) (μ.map Prod.fst) ∧
        WeakData E μ ν (Q ∘ φ) mix ∧ MixedLimit F q φ mix ∧
        Readings F E r C R g q P Q


theorem MeasuredInput.waves (h : MeasuredInput d) : WaveInputs d :=
  fun E hE r hr F hF R hR C hC g q P he =>
    h E hE r hr F hF R hR C hC g q P (he.controlled hR)

open Stacks.Short

theorem energy_models (hd : 2 ≤ d) (iv : LocalDirichlet d)
    (hp : LocalSlices d) (hm : FrozenLaw d) (h₁ : MeasuredInput d) (h₂ : Propagates d) :
    Stretch.ModelEstimates d :=
  wave_models hd iv hp hm h₁.waves h₂

end Stacks.Micro
