-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.SlabsLow
public import Stacks.SlabsProjection
public import Stacks.SlabsSurface

@[expose] public section

noncomputable section
namespace Stacks.Slabs

open Drum MeasureTheory Filter Set Topology Stacks.Stretch
open scoped ContDiff ENNReal RealInnerProductSpace

variable {d : ℕ}

/-- The volume-to-area bound for the image in the shortest singular direction.
The projection argument works for arbitrary bounded open sets of finite
boundary area. Smoothness supplies this finiteness before taking real values. -/
theorem area (hd : 2 ≤ d) (a : Test d) (R : ℝ) (hs : Smooth a.U)
    (hr : 0 < R) (hR : a.U ⊆ Metric.ball 0 R) :
    vol a.D ≤ R * (a.short * Stretch.area a.D) := by
  cases d with
  | zero => omega
  | succ n =>
    obtain ⟨e,he,h⟩ := enclosure a hR
    rw [← mul_assoc, mul_comm R]
    exact directional_area_of_finite (by omega) a.domain.1 a.domain.2.1
      (image_surface_finite hs a.A) he (mul_pos a.short_pos hr) h

/-- Both slab estimates, at the original scale of the linear map. -/
theorem slab (hd : 2 ≤ d) : Stretch.Slab d :=
  ⟨low, area hd⟩

end Stacks.Slabs
end
