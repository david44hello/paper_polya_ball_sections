-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.MeanSlope
public import Stacks.SmoothRecovery

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Packets Stacks.Edges Metric
open scoped ContDiff ENNReal
namespace Stacks.Short
variable {d : ℕ} {σ : ℝ} {P : ℕ → Problem d σ}

/-- The first Riesz mean controls a difference quotient on a large
fixed window. For the difference between that quotient and the
sharp count, use the paired packet increments at each fixed shift. -/
theorem recover (hd : 2 ≤ d) : Recovery d := by
  intro D q v S hq hv hc hm hb hw
  exact sharp_slope hd (q := q)
    (V := fun j => leading (D j) (v j)) (W := fun j => second (D j) (v j))
    (N := fun j => countAt (S j) (v j)) (R := fun j => meanCount (S j) (v j))
    hq hb (fun j => (countAt_mono _ _).locallyIntegrable)
    (fun j => mean_increment _ _) (hm.shift S hq)
    (fun L _ => hw.window_bound S hc hv hq L) (hw.symmetric S hc hv hq)

/-- On the smooth part of the paper there are two outstanding
inputs, for short-time estimates and for smooth reflected packets.
The earlier one-term graph estimate suffices on discarded patches. -/
theorem packet_models (hd : 2 ≤ d) (iv : LocalDirichlet d)
    (hs : ShortEstimates d) (hp : PacketPropagation d) : Stretch.ModelEstimates d :=
  model_recovery hd (recover hd) hs hp iv

end Stacks.Short
