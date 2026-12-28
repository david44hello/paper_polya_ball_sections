-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.Chord

@[expose] public noncomputable section
open MeasureTheory Real
open scoped RealInnerProductSpace ENNReal
namespace Drum.Axial

/-- Dimension d uses a transverse ball of dimension d−1. -/
def sharpWeight (d : ℕ) (x : ℝ) :=
  let z : Euc (d - 1) :=
    if h : 0 < d - 1 then EuclideanSpace.single ⟨0,h⟩ x else 0
  Stacks.Chord.W z / Stacks.Chord.J (d-1)

/-- Lemma B3.1 expressed as a count gap, retaining all axes. -/
def SharpCount : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ U : Set (Euc d), IsOpen U → volume U < ⊤ →
    ∀ e : Euc d, ‖e‖ = 1 → ∀ E : ℝ, 0 < E →
    Integrable (fun ξ => ‖ceP U ξ‖ ^ 2) ∧
    Integrable (fun ξ => sharpWeight d (ceR e ξ / √E) * ‖ceP U ξ‖ ^ 2) ∧
    -countGap U E ≤ weylConst 0 d * E ^ ((d : ℝ) / 2) *
      (∫ ξ, sharpWeight d (ceR e ξ / √E) * ‖ceP U ξ‖ ^ 2)

end Drum.Axial
