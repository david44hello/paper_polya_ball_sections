-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.PolytopeGap
public import Stacks.PolytopeInterval
public import Stacks.PolytopeLocalization
public import Stacks.PolytopeReturns

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Drum
open scoped Pointwise RealInnerProductSpace

namespace Stacks.Polytope

/-! ### Theorem A1.5

The first conclusion is `uniformWeyl_of_localization`. The three-dimensional
conclusions below use the same localization, section bracketing and the
planar counting bound. The interval bound is proved in this development.
The analytic inputs are explicit hypotheses.
-/

/-- The two estimates together with strict Pólya above a common index. -/
theorem three_dimensional {M : ℕ} (hM : 4 ≤ M)
    (localization : Localization 3 M) (bracketing : SectionBracketing M)
    (planar : SectionBound 2) :
    UniformWeyl 3 M ∧ UniformGap M ∧ HighIndex M := by
  have hw := uniformWeyl_of_localization (by decide) localization
  have hg := uniformGap_of_weyl hM hw bracketing interval_bound planar
  exact ⟨hw,hg,highIndex_of_gap hw hg⟩

/-- In particular the common threshold applies to all open tetrahedra presented
by their four bounding half spaces. -/
theorem four_walls (localization : Localization 3 4) (bracketing : SectionBracketing 4)
    (planar : SectionBound 2) : HighIndex 4 :=
  (three_dimensional (by decide) localization bracketing planar).2.2

end Stacks.Polytope
end
