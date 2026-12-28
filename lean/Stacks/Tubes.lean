-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.Means
public import Drum.Proofs.Scale
public import Stacks.StretchConverse
public import Stacks.TubesSmooth
public import Stacks.TubesModes

/-!
# Cylinders for the converse of Theorem A1.4

The coordinates put the interval in the first block of the product count.
After stretching by a factor L, the contracted cylinder has half-length Lr.
Separation and the exact interval count give a floor for each transverse
mode. This finite comparison avoids taking a limit of full spectral sums.

The intermediate smooth convex body is obtained from a finite sum of
exponentials of affine functions separating the compact inner cylinder from
the frontier of the outer one.
-/

@[expose] public section

noncomputable section
namespace Stacks.Tubes

open Drum MeasureTheory Set Stretch
open scoped ContDiff ENNReal RealInnerProductSpace

variable {d : ℕ}

/-- All geometric and spectral fields of the product construction. -/
def products (hd : 2 ≤ d) : Stretch.Products d where
  e := join hd
  A := stretch (pole hd)
  axes _ hL := axes hd _ hL
  volume _ hL V _ := stretch_vol _ hL V
  size _ hu := size hd hu
  smooth _ hu hc _ ha _ hr := smooth hd hu hc ha hr
  modes _ hu _ a _ _ hr _ hv hi _ hL _ hk S := modes hd hu a hr.1 hv hi hL hk S

/-- Theorem A1.4, implication (2) to (1). -/
theorem converse (hd : 2 ≤ d) (h : FixedConvex d) : HalfOrder d :=
  h.half hd (products hd) (fun _ hu => finite_spectrum (by omega) hu.isFiniteVolOpen)

end Stacks.Tubes
end
