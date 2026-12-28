-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.MicroTemporalTests

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Packets Stacks.Billiard Metric
open scoped ContDiff RealInnerProductSpace FourierTransform
namespace Stacks.Micro
variable {d : ℕ} {E : Set (Euc d)} {r C : ℝ}
    {A R : ℕ → ℝ} {μ : Measure (Phase d)} {ν : Measure (Impact d)}
    {P Q : ℕ → (ℝ → ℝ) → ℝ → ℝ}
    {F : MovingFrame d} {g q : ℕ → ℝ → Euc d → ℂ} {φ : ℕ → ℕ}

variable {ρ : Measure (Phase d)} {mix : (Phase d → ℝ) → ℝ}

theorem Readings.nonzero (hs : Readings F E r C R g q P Q) (hR : Tendsto R atTop atTop)
    (hc : 0 ≤ C) (hφ : StrictMono φ) (he : ControlledInput F E r C R g q P)
    (ht : TemporalTests ρ (fun z => z.1.1) Prod.snd (Q ∘ φ)) :
    ∀ z ∈ ρ.support, z.2 ≠ 0 := by
  have hg : Generates F E r C R g q P := by
    filter_upwards [he] with j hj
    obtain ⟨W,hu,hq,hp,_⟩ := hj
    exact ⟨W,hu,hq,hp⟩
  have hi : ∀ ψ : ℝ → ℝ, Weight ψ → ∀ u b : ℝ, 0 < b → ∀ᶠ j in atTop,
      IntegrableOn (P j ψ) (ball u b) := by
    intro ψ hψ u b _
    filter_upwards [hg] with j hj
    obtain ⟨W,_,_,hW⟩ := hj
    rw [hW]
    exact ((cont_majorant W hψ).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  obtain ⟨hI,M,hM,hS⟩ := hs.samples hR hφ hi
  intro z hz
  have hv := ht.visible continuous_fst.fst continuous_snd z hz
  have hb := (hv.compare hM hS hI).shell (hg.thin hR hc hφ)
  exact abs_pos.mp (lt_of_lt_of_le (by norm_num) hb.1)

/-- The external construction supplies the full tangential Neumann measure for ρ and its outgoing lift on the nonelliptic part for ν.
Here ρ satisfies temporal domination tests. Each support point of ν matches a support point of ρ in time and temporal frequency,
with inwardness at nonzero temporal frequency. The fields do not identify ρ as a trace or ν as a pushforward. -/
structure Defect (E : Set (Euc d)) (μ ρ : Measure (Phase d)) (ν : Measure (Impact d))
    (Q : ℕ → (ℝ → ℝ) → ℝ → ℝ) (mix : (Phase d → ℝ) → ℝ) : Prop where
  finite : IsLocallyFiniteMeasure μ
  wallFinite : IsLocallyFiniteMeasure ν
  base : ∀ z ∈ μ.support, z.1.2.1 ∈ closure E
  interior : TemporalTests μ (fun z => z.1.1) Prod.snd Q
  boundary : TemporalTests ρ (fun z => z.1.1) Prod.snd Q
  lift : ∀ b ∈ ν.support, (∃ z ∈ ρ.support, b.1.1.1 = z.1.1 ∧ b.1.2 = z.2) ∧
    (b.1.2 ≠ 0 → inward E b)
  transport :
    (∀ z ∈ μ.support, ‖z.1.2.2‖ = |z.2| ∧ z.2 ≠ 0) →
    (∀ z ∈ ρ.support, z.2 ≠ 0) →
    ∀ f : Phase d → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      Integrable (hamilton f) μ ∧ Integrable (jump f) ν ∧
      -(∫ z, hamilton f z ∂μ) = 2*mix f + ∫ b, jump f b ∂ν

theorem Defect.weak (h : Defect E μ ρ ν Q mix) (hp : CharTest μ)
    (hz : ∀ z ∈ ρ.support, z.2 ≠ 0) : WeakData E μ ν Q mix := by
  refine ⟨h.finite,h.wallFinite,h.base,hp,h.interior.visible continuous_fst.fst continuous_snd,
    ?_,fun b hb => (h.lift b hb).2,fun hm _ => h.transport hm hz⟩
  intro b hb
  obtain ⟨z,hs,h₁,h₂⟩ := (h.lift b hb).1
  rw [h₁,h₂]
  exact h.boundary.visible continuous_fst.fst continuous_snd z hs

end Stacks.Micro
