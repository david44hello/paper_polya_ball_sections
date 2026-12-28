-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.MicroForce

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Packets Stacks.FreeWave Metric
open scoped ContDiff RealInnerProductSpace FourierTransform
namespace Stacks.Micro
variable {d : ℕ} {D : Set (Euc d)} {k : ℝ} (S : Patch.Spectrum D k)
    {v : Euc d → ℝ} {w : Euc d} {A : ℝ}

open Stacks.Short Stacks.Polytope Stacks.Billiard
variable {U : ℕ → Set (Euc d)} {q R : ℕ → ℝ}
    (T : ∀ j, Patch.Spectrum (U j) (q j))

variable {E K : Set (Euc d)} {r a b : ℝ}

/-- The ambient diffeomorphism realizes a family of metrics on one
fixed compact manifold. -/
structure MovingFrame (d : ℕ) where
  e : ℕ → Euc d ≃ₜ Euc d
  smooth : ∀ j, ContDiff ℝ ∞ (e j) ∧ ContDiff ℝ ∞ (e j).symm
  forward : Close (fun j => e j)
  backward : Close (fun j => (e j).symm)

def pull (F : MovingFrame d) (g : ℕ → ℝ → Euc d → ℂ) (j : ℕ) (s : ℝ) :=
  g j s ∘ F.e j

/-- Propagation on a fixed bounded smooth model with varying smooth
pullback metrics. Real modes of either sign are permitted. -/
def CompactWaves (d : ℕ) :=
  ∀ E : Set (Euc d), Stretch.Smooth E → ∃ Γ : Travel d, UnitPaths E Γ ∧
    ∀ (r : ℝ), 0 < r → ∀ F : MovingFrame d, ∀ R : ℕ → ℝ, Tendsto R atTop atTop →
    ∀ g : ℕ → ℝ → Euc d → ℂ,
    (∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ j in atTop, Forced (F.e j '' E) (r+2) (2*π*R j) M (g j)) →
    ∃ (ψ : ℕ → ℕ) (Z : Front d), StrictMono ψ ∧
      Detects (pull F g ∘ ψ) (R ∘ ψ) Z ∧ ReturnsToInitial Z Γ r

theorem CompactWaves.windows (h : CompactWaves d) : WindowLaw d := by
  intro E hE
  obtain ⟨Γ,hΓ,hp⟩ := h E hE
  refine ⟨Γ,hΓ,?_⟩
  intro r hr U _ A B q T R hR g hg
  let F : MovingFrame d := ⟨A.e,A.smooth,A.forward,A.backward⟩
  exact hp r hr F R hR (screened B g) (force T A B hR hg)

theorem compact_models (hd : 2 ≤ d) (iv : LocalDirichlet d)
    (hp : LocalSlices d) (hm : FrozenLaw d) (h : CompactWaves d) : Stretch.ModelEstimates d :=
  window_models hd iv hp hm h.windows

end Stacks.Micro
