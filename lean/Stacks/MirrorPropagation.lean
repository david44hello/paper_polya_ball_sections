-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.MirrorForm
public import Stacks.ProbeLimit

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Slabs Stacks.WallCos Stacks.Edges
open scoped ENNReal RealInnerProductSpace
namespace Stacks.Polytope.Sample.Window
variable {d M : ℕ} {P : Body (d+1) M} {k R : ℝ} {Q : Sample P k R} {i : Fin Q.net.n}
  (A : Q.Window i)

theorem all_balls : A.Balls (duration d) := by
  intro f hf hr x hx hψ
  have hp := Q.radius_pos i
  have hc : dist x (Q.net.c i) < 5 * Q.radius i :=
    Metric.mem_ball.mp (Q.net.support i (subset_tsupport _ hψ))
  obtain ⟨δ,hδ,hsub⟩ := Metric.isOpen_iff.mp P.isOpen x hx
  have htail : Patch.Spectrum.tail_sum P.region (Q.radius i) f :=
    LocalCount.summable_mode Q.spec hp (hf.decay hr)
  filter_upwards [Ioo_mem_nhdsGT (half_pos hδ),
    Ioo_mem_nhdsGT (by positivity : 0 < Q.radius i / 8)] with s hs ht
  have hu : Metric.closedBall x (2*s) ⊆ P.region :=
    (Metric.closedBall_subset_ball (by linarith [hs.2])).trans hsub
  apply Q.spec.ball_probe htail (kernel_cont Q.spec.dim A.depth_cont A.ordinate_cont _ hf.cont hr)
    hs.1 hu
  intro v hv h
  apply A.test_form hv _ hf hr
  intro z hz
  exact Metric.mem_ball.mpr (by
    linarith [ht.2,Metric.mem_closedBall.mp (h hz),dist_triangle z x (Q.net.c i)])

end Stacks.Polytope.Sample.Window

namespace Stacks.Polytope
variable {d M : ℕ}

/-- No external wave identity is needed at short times. -/
theorem finite_speed (d : ℕ) : BallPropagation d :=
  ⟨Sample.Window.duration d,Sample.Window.duration_pos d,fun _ _ A => A.all_balls⟩

theorem flat (d : ℕ) : FlatPropagation d := flat_of_balls (finite_speed d)

theorem rough {P : ℕ → Body (d+1) M} {k : ℕ → ℝ} (S : Sequence P k) :
    S.Rough := S.rough (S.from_propagation (flat d))

theorem regular_weyl (hd : 1 ≤ d) (hr : Reflections d M) : UniformWeyl (d+1) M :=
  compared_weyl hd (flat d) hr

theorem regular_three (hm : 4 ≤ M) (hr : Reflections 2 M) (tw : Stretch.PlanarCount) :
    UniformWeyl 3 M ∧ UniformGap M ∧ HighIndex M :=
  compared_three hm (flat 2) hr tw

end Stacks.Polytope
