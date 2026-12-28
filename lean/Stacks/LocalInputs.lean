-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.LocalLarge
public import Stacks.SmoothClaims

@[expose] public noncomputable section
open Drum MeasureTheory Set Filter Topology
namespace Stacks.LocalCount

/-- Outstanding smooth local assertions at diverging frequency. -/
def SmoothInputs (d : ℕ) : Prop :=
  ∀ (x : ℕ → Stretch.Test d) (U : Stretch.Domain d) (A : Stretch.Atlas x U)
    (T : Bounded.Op d), Tendsto (fun j => (x j).reverseMap) atTop (𝓝 T) →
    Tendsto (fun j => (x j).freq) atTop atTop →
    (Tendsto (fun j => (x j).ratio 1) atTop atTop ∨ U = Stretch.ball d) →
      A.Large ∧ A.AtModels T

theorem smooth {d : ℕ} (h : SmoothInputs d) : Stretch.ModelEstimates d := by
  intro x U A T ht hk ha
  obtain ⟨hc,hl⟩ := h _ _ A _ ht hk ha
  exact ⟨A.rough hc,hl⟩

/-- At the polytope floor no additional wave estimate is needed. -/
def PolyInputs (d M : ℕ) : Prop :=
  ∀ {P : ℕ → Polytope.Body d M} {k : ℕ → ℝ} (S : Polytope.Sequence P k),
    S.Flat ∧ S.Refined

theorem poly {d M : ℕ} (h : PolyInputs d M) : Polytope.LocalEstimates d M := by
  intro P k S
  exact ⟨S.rough (h S).1,(h S).2⟩

end Stacks.LocalCount
