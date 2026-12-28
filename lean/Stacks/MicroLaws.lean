-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.MicroGenerates

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Packets Stacks.Billiard Metric
open scoped ContDiff RealInnerProductSpace FourierTransform
namespace Stacks.Micro
variable {d : ℕ} {E : Set (Euc d)} {r : ℝ}

variable {A : ℕ → ℝ} {μ : Measure (Phase d)} {ν : Measure (Impact d)}
    {P : ℕ → (ℝ → ℝ) → ℝ → ℝ}

/-- Interior and boundary data before imposing the support hypotheses
of the transport equation. The mixed functional uses the sign of the
source in the wave equation. -/
structure WeakData (E : Set (Euc d)) (μ : Measure (Phase d)) (ν : Measure (Impact d))
    (P : ℕ → (ℝ → ℝ) → ℝ → ℝ) (mix : (Phase d → ℝ) → ℝ) : Prop where
  finite : IsLocallyFiniteMeasure μ
  wallFinite : IsLocallyFiniteMeasure ν
  base : ∀ z ∈ μ.support, z.1.2.1 ∈ closure E
  tests : CharTest μ
  timeInterior : ∀ z ∈ μ.support, Visible P z.1.1 z.2
  timeWall : ∀ b ∈ ν.support, Visible P b.1.1.1 b.1.2
  lift : ∀ b ∈ ν.support, b.1.2 ≠ 0 → inward E b
  transport :
    (∀ z ∈ μ.support, ‖z.1.2.2‖ = |z.2| ∧ z.2 ≠ 0) →
    (∀ b ∈ ν.support, b.1.2 ≠ 0) →
    ∀ f : Phase d → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      Integrable (hamilton f) μ ∧ Integrable (jump f) ν ∧
      -(∫ z, hamilton f z ∂μ) = 2*mix f + ∫ b, jump f b ∂ν

variable {F : MovingFrame d} {C : ℝ} {R : ℕ → ℝ} {g q : ℕ → ℝ → Euc d → ℂ}
    {mix : (Phase d → ℝ) → ℝ}

def LocalMix (F : MovingFrame d) (q : ℕ → ℝ → Euc d → ℂ) (mix : (Phase d → ℝ) → ℝ) :=
  ∀ a : ℝ, localSource F q a →
    ∀ f : Phase d → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      (∀ z ∈ tsupport f, ‖z.1.2.1‖ < a) → mix f = 0

theorem WeakData.flux (h : WeakData E μ ν P mix) (ht : ThinTime P)
    (hl : LocalMix F q mix) (hs : localSource F q r) : Flux E r μ ν := by
  have hc (z) (hz : z ∈ μ.support) := characteristic h.finite h.tests z hz
  have hi (z) (hz : z ∈ μ.support) := (h.timeInterior z hz).shell ht
  have hw b hb := ((h.timeWall b hb).shell ht).1
  have hn (b) (hb : b ∈ ν.support) : b.1.2 ≠ 0 :=
    abs_pos.mp (lt_of_lt_of_le (by norm_num) (hw b hb))
  refine ⟨h.finite,h.wallFinite,fun z hz => ⟨h.base z hz,hc z hz,hi z hz⟩,
    fun b hb => h.lift b hb (hn b hb),?_⟩
  intro f hd hf he
  have ht' := h.transport (fun z hz => ⟨hc z hz,
    abs_pos.mp (lt_of_lt_of_le (by norm_num) (hi z hz).1)⟩) hn f hd hf
  rw [hl r hs f hd hf he,mul_zero,zero_add] at ht'
  exact ht'

/-- The outside inputs at the level of local semiclassical measures.
The transport identity is conditional on both spectral support tests. -/
def BoundaryMeasures (d : ℕ) :=
  ∀ E : Set (Euc d), Stretch.Smooth E →
    ∀ (r : ℝ), 0 < r → ∀ F : MovingFrame d, ApproachesFlat F →
    ∀ R : ℕ → ℝ, Tendsto R atTop atTop →
    ∀ C : ℝ, 0 ≤ C → ∀ (g q : ℕ → ℝ → Euc d → ℂ) (P : ℕ → (ℝ → ℝ) → ℝ → ℝ),
      Generates F E r C R g q P →
    ∃ (φ : ℕ → ℕ) (μ : Measure (Phase d)) (ν : Measure (Impact d))
        (mix : (Phase d → ℝ) → ℝ),
      StrictMono φ ∧ Measured (pull F g ∘ φ) (R ∘ φ) (μ.map Prod.fst) ∧
        WeakData E μ ν (P ∘ φ) mix ∧ LocalMix F q mix

theorem BoundaryMeasures.law (h : BoundaryMeasures d) : MeasureLaw d := by
  rintro E hE r hr F hF R hR g ⟨C,hC,hg⟩
  obtain ⟨q,P,he⟩ := generate hg
  obtain ⟨φ,μ,ν,m,hφ,ht,hw,hl⟩ := h E hE r hr F hF R hR C hC g q P he
  exact ⟨φ,μ,ν,hφ,ht,hw.flux (he.thin hR hC hφ) hl he.off⟩

open Short

theorem boundary_models (hd : 2 ≤ d) (iv : LocalDirichlet d)
    (hp : LocalSlices d) (hm : FrozenLaw d) (h₁ : BoundaryMeasures d) (h₂ : Propagates d) :
    Stretch.ModelEstimates d :=
  propagated_models hd iv hp hm h₁.law h₂

end Stacks.Micro
