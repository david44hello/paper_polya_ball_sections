-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.MicroDomain

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Packets Stacks.Billiard Metric
open scoped ContDiff RealInnerProductSpace FourierTransform
namespace Stacks.Micro
variable {d : ℕ} {E : Set (Euc d)} {r C : ℝ}
    {A R : ℕ → ℝ} {μ : Measure (Phase d)} {ν : Measure (Impact d)}
    {P Q : ℕ → (ℝ → ℝ) → ℝ → ℝ}
    {F : MovingFrame d} {g q : ℕ → ℝ → Euc d → ℂ} {φ : ℕ → ℕ}

variable {I : Finset ℕ} {L : ℕ → ℝ} {u f : ℕ → Euc d → ℝ} {a : ℝ}

/-- Dirichlet solution in the moving Euclidean chart. In the weak
equation the elliptic error f occurs with a minus sign. -/
structure Solution (E : Set (Euc d)) (I : Finset ℕ) (L : ℕ → ℝ)
    (u f : ℕ → Euc d → ℝ) : Prop where
  boundary : ∀ t, ZeroBoundary E (oscillate I L u t)
  velocity : ∀ t x, HasDerivAt (fun s => oscillate I L u s x) (speedField I L u t x) t
  second : ∀ t x, HasDerivAt (fun s => speedField I L u s x) (acceleration I L u t x) t
  equation : ∀ t, ∀ v ∈ testFunctions E,
    (∫ x, acceleration I L u t x * v x) - (∫ x, oscillate I L u t x * FreeWave.lap v x) =
      -(∫ x, oscillate I L f t x * v x)

theorem Component.solution (H : Component E r a C I L u f) :
    Solution E I L u f := by
  refine ⟨fun t => linear_domain H.condition (fun i => Real.cos (L i*t)),
    oscillate_deriv,speed_deriv,?_⟩
  intro t v hv
  let c := fun i => Real.cos (L i*t)
  have hi : MemLp (oscillate I L f t) 2 := linear_lp c H.source
  have hj : MemLp (acceleration I L u t) 2 := linear_lp _ H.data
  have he : linear I c (imageMode L u f) = fun x => acceleration I L u t x + oscillate I L f t x := by
    funext x
    simp only [acceleration,linear,oscillate,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold imageMode c
    ring
  have hw : oscillate I L u t = linear I c u := rfl
  rw [hw,H.distribution c hv,he]
  simp only [add_mul]
  have h₁ : Integrable (fun x => acceleration I L u t x * v x) := hj.integrable_mul (lp_test hv)
  have h₂ : Integrable (fun x => oscillate I L f t x * v x) := hi.integrable_mul (lp_test hv)
  rw [integral_add h₁ h₂]
  ring

def Solutions (F : MovingFrame d) (E : Set (Euc d)) (r C : ℝ) (R : ℕ → ℝ)
    (g q : ℕ → ℝ → Euc d → ℂ) (P : ℕ → (ℝ → ℝ) → ℝ → ℝ) :=
  ∀ᶠ j in atTop, ∃ W : Expansion (F.e j '' E) (r+2) (2*π*R j) C,
    g j = W.fieldAt ∧ q j = W.source ∧ P j = W.temporalMajorant ∧ W.bounded ∧
    Solution (F.e j '' E) W.I W.L W.u W.f ∧ Solution (F.e j '' E) W.I W.L W.z W.h

theorem ControlledInput.solutions (h : ControlledInput F E r C R g q P) :
    Solutions F E r C R g q P := by
  filter_upwards [h] with j hj
  obtain ⟨W,hu,hq,hp,hb⟩ := hj
  exact ⟨W,hu,hq,hp,hb,W.realPart.solution,W.imagPart.solution⟩

end Stacks.Micro
