-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.Regular
public import Stacks.SobolevEven

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped FourierTransform
namespace Stacks.Sobolev

/-- Fourier regularity at order (m-1)/2 gives both distributional endpoint
conditions. Support of the weak derivatives follows from that of the input. -/
theorem regular {m : ℕ} (hm : 1 ≤ m) {R : ℝ} (hr : 0 < R) {f : ℝ → ℝ}
    (hs : Even.Supported R f) (hi : Integrable f) (h2 : MemLp f 2 volume)
    (hw : Integrable (fun k : ℝ => (1+|k|)^(m-1) * ‖𝓕 (fun x => (f x : ℂ)) k‖^2)) :
    Ball.Regular m f := by
  change Weight (m-1) f at hw
  constructor
  · intro n hn
    rw [show m-1 = 2*n+1 by omega] at hw
    exact even n hr hs hi h2 hw
  · intro L hL j hj
    exact odd j hs hi h2 hw (by omega)

end Stacks.Sobolev
