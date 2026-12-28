-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.InverseJet
public import Stacks.ShortSource
public import Stacks.EdgeSmooth

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

namespace Stacks.Short
variable {d : ℕ}

theorem single_chart (hd : 2 ≤ d) (h : LocalDirichlet d) : SingleChart d :=
  of_local hd h (inverse_jet (d := d))

theorem rough (hd : 2 ≤ d) (h : LocalDirichlet d)
    {x : ℕ → Stretch.Test d} {U : Stretch.Domain d} (A : Stretch.Atlas x U) :
    A.Rough := A.rough (large_chart A (single_chart hd h))

theorem estimates_local (hd : 2 ≤ d) (h : LocalDirichlet d)
    (p : LocalPropagation d) : Stretch.ModelEstimates d :=
  estimates_of_propagation (single_chart hd h) p

end Stacks.Short
