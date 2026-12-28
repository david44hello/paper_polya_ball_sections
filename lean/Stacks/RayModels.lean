-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.ShortIvrii
public import Stacks.ModelRays
public import Stacks.PolyAccum

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Stacks.Edges
namespace Stacks.Short
variable {d : ℕ}

/-- Long-time input once the limiting table is classified and the
nonreturn property established. -/
def Propagation (d : ℕ) :=
  ∀ σ : ℝ, 0 < σ → 20 * σ ≤ 1 → ∀ P : ℕ → Problem d σ,
    Problem.Uniform P → ∀ H : Convergence P, Stretch.NoReturn H.V H.f H.T H.a →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ PatchData.Separated (fun j => (P (φ j)).data)

theorem local_of_rays (hd : 2 ≤ d) (h : Propagation d) : LocalPropagation d := by
  rintro σ hs hl P hu ⟨H⟩
  exact h σ hs hl P hu H (H.model.no_return hd)

theorem local_models (hd : 2 ≤ d) (iv : LocalDirichlet d) (hp : Propagation d) :
    Stretch.ModelEstimates d :=
  estimates_local hd iv (local_of_rays hd hp)

end Stacks.Short
