-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.MicroInitial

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

abbrev Front (d : ℕ) := Set (ℝ × Euc d × Euc d)

variable {g : ℕ → ℝ → Euc d → ℂ} {Z : Front d} {a b : ℝ}

/-- Position, momentum, and localized Fourier tests for a space-time
semiclassical measure projected off the temporal frequency. -/
structure Detects (g : ℕ → ℝ → Euc d → ℂ) (R : ℕ → ℝ) (Z : Front d) : Prop where
  space : ∀ x p, (0,x,p) ∈ Z → ∀ δ : ℝ, 0 < δ →
    ¬ NearZero (fun j t => ∫ y in ball x δ, ‖g j t y‖^2)
  freq : ∀ x p, (0,x,p) ∈ Z → ∀ δ : ℝ, 0 < δ →
    ¬ NearZero (fun j t => ∫ ξ in ball (R j • p) (R j * δ), ‖𝓕 (g j t) ξ‖^2)
  scan : ∀ (v : Euc d → ℝ), v ∈ testFunctions univ → ∀ (p : Euc d) (a b : ℝ),
    (∀ t ∈ timesAway a b, ∀ x ∈ tsupport v, (t,x,p) ∉ Z) →
      dissipates g R v p a b

theorem Detects.initial (h : Detects (shifted T R v w) R Z)
    (H : LocalWalls U D) (hv : v ∈ testFunctions D) (hw : ‖w‖ = 1)
    (hr : Tendsto R atTop atTop) {x p : Euc d} (hz : (0,x,p) ∈ Z) :
    x ∈ tsupport v ∧ p = w := by
  constructor
  · by_contra hn
    obtain ⟨δ,hδ,hs⟩ := near_position T H hv hw hr hn
    exact h.space _ _ hz δ hδ hs
  by_contra hn
  obtain ⟨δ,hδ,hs⟩ := near_momentum T H hv hw hr hn
  exact h.freq _ _ hz δ hδ hs

/-- The initial state has bounded energy in L² and lies in
the spectral interval [πR,4πR] of the frequency operator. -/
def InBand (T : ∀ j, Patch.Spectrum (U j) (q j))
    (R : ℕ → ℝ) (g : ℕ → ℝ → Euc d → ℂ) :=
  ∃ C : ℝ, ∀ j, ∃ u z : ℕ → ℝ,
    (∑ i ∈ band (T j) (2*π*R j), ((u i)^2 + (z i)^2)) ≤ C ∧
    ∀ t, g j t = pair
      (field (T j) (band (T j) (2*π*R j)) (fun i => Real.cos (angle (U j) t i)*u i))
      (field (T j) (band (T j) (2*π*R j)) (fun i => Real.cos (angle (U j) t i)*z i))

theorem shifted_band (hv : v ∈ testFunctions univ) (R : ℕ → ℝ) (w : Euc d) :
    InBand T R (shifted T R v w) := by
  refine ⟨2 * mass v,fun j => ?_⟩
  let p := R j • w
  let I := band (T j) (2*π*R j)
  have hh (b : ℝ) : ∑ i ∈ I, project (T j) (pulse v p b) i ^ 2 ≤ mass v := by
    have hi := lp_test (pulse_test hv p b)
    exact (bessel _ hi I).trans ((setIntegral_le_integral hi.integrable_sq
      (.of_forall fun _ => sq_nonneg _)).trans (pulse_sq hv p b))
  refine ⟨project (T j) (pulse v p 0),project (T j) (pulse v p (π/2)),?_,fun _ => rfl⟩
  rw [Finset.sum_add_distrib,two_mul (mass v)]
  exact add_le_add (hh 0) (hh _)

end Stacks.Micro
