-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.MicroSymbol

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Packets Stacks.Billiard Metric
open scoped ContDiff RealInnerProductSpace FourierTransform
namespace Stacks.Micro
variable {d : ℕ} {E : Set (Euc d)} {r C : ℝ}
    {A R : ℕ → ℝ} {μ : Measure (Phase d)} {ν : Measure (Impact d)}
    {P Q : ℕ → (ℝ → ℝ) → ℝ → ℝ}
    {F : MovingFrame d} {g q : ℕ → ℝ → Euc d → ℂ} {φ : ℕ → ℕ}

variable {I : Finset ℕ} {L : ℕ → ℝ} {u z : ℕ → Euc d → ℝ}
    {v w : Euc d → ℝ} {a M : ℝ} {ψ : ℝ → ℝ} {σ : Measure (Euc d)}

/-- Uniform Dirichlet graph norm to normal trace estimate along
smooth identifications. The conclusion is the finite-family form
of a bounded linear trace map. It uses no spectral restriction. -/
def GraphTrace (d : ℕ) :=
  ∀ E : Set (Euc d), Stretch.Smooth E → ∀ F : MovingFrame d, ApproachesFlat F →
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ j in atTop, let D := F.e j '' E
      ∀ (I : Finset ℕ) (u v : ℕ → Euc d → ℝ),
        (∀ i ∈ I, ZeroBoundary D (u i)) → (∀ i ∈ I, MemLp (v i) 2) →
        (∀ i ∈ I, ∀ ψ ∈ testFunctions D, (∫ x, u i x * FreeWave.lap ψ x) =
            ∫ x, v i x * ψ x) →
        ∃ p : ℕ → Euc d → ℝ, (∀ i ∈ I, InwardDerivative D (u i) (v i) (p i)) ∧
          ∀ c : ℕ → ℝ, realPower (boundaryArea D) I p c ≤ M * (sumPower I c u + sumPower I c v)

def HasTrace (F : MovingFrame d) (E : Set (Euc d)) (r C : ℝ) (R : ℕ → ℝ)
    (g q w : ℕ → ℝ → Euc d → ℂ) (P Q : ℕ → (ℝ → ℝ) → ℝ → ℝ) :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ j in atTop,
    ∃ (W : Expansion (F.e j '' E) (r+2) (2*π*R j) C) (T : NormalData W M),
      g j = W.fieldAt ∧ q j = W.source ∧ w j = pulseSum W.I W.L T.p T.s ∧
        P j = W.temporalMajorant ∧ Q j = T.observation ∧ W.bounded ∧
        Solution (F.e j '' E) W.I W.L W.u W.f ∧ Solution (F.e j '' E) W.I W.L W.z W.h

variable {w₀ : ℕ → ℝ → Euc d → ℂ}

theorem HasTrace.observed (h : HasTrace F E r C R g q w₀ P Q) :
    Observed F E r C R g q P Q := by
  obtain ⟨M,hM,h⟩ := h
  refine ⟨M,hM,?_⟩
  filter_upwards [h] with j hj
  obtain ⟨W,T,hg,hq,_,hp,ht,_⟩ := hj
  exact ⟨W,T,hg,hq,hp,ht⟩

theorem GraphTrace.apply (h : GraphTrace d) (hE : Stretch.Smooth E) (hF : ApproachesFlat F)
    (he : Solutions F E r C R g q P) :
    ∃ w Q, HasTrace F E r C R g q w P Q := by
  obtain ⟨M,hM,ht⟩ := h E hE F hF
  have hh : ∀ᶠ j in atTop, ∃ w Q,
      ∃ (W : Expansion (F.e j '' E) (r+2) (2*π*R j) C) (T : NormalData W M),
      g j = W.fieldAt ∧ q j = W.source ∧ w = pulseSum W.I W.L T.p T.s ∧
        P j = W.temporalMajorant ∧ Q = T.observation ∧ W.bounded ∧
        Solution (F.e j '' E) W.I W.L W.u W.f ∧ Solution (F.e j '' E) W.I W.L W.z W.h := by
    filter_upwards [ht,he] with j hj hu
    obtain ⟨W,hg,hq,hp,hb,hu,hv⟩ := hu
    obtain ⟨p,h₁,hp'⟩ := hj _ _ _ W.realPart.condition W.realPart.image
      (fun i hi _ hψ => W.realPart.transfer i hi hψ)
    obtain ⟨s,h₂,hs'⟩ := hj _ _ _ W.imagPart.condition W.imagPart.image
      (fun i hi _ hψ => W.imagPart.transfer i hi hψ)
    let T : NormalData W M :=
      ⟨p,s,h₁,h₂,fun c => ⟨integral_nonneg fun _ => sq_nonneg _,hp' c⟩,
        fun c => ⟨integral_nonneg fun _ => sq_nonneg _,hs' c⟩⟩
    exact ⟨_,_,W,T,hg,hq,rfl,hp,rfl,hb,hu,hv⟩
  obtain ⟨n,hn⟩ := eventually_atTop.1 hh
  choose! w Q hQ using hn
  exact ⟨w,Q,M,hM,eventually_atTop.2 ⟨n,hQ⟩⟩

end Stacks.Micro
