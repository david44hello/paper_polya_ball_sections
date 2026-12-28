-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.WallKernel
public import Stacks.ModeTail
public import Stacks.ModeTrace
public import Stacks.EdgeSchwartz
public import Stacks.WallRetained

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Slabs Stacks.WallCos Stacks.Edges
open scoped ENNReal RealInnerProductSpace
namespace Stacks.Polytope.Sample.Window
variable {d M : ℕ} {P : Body (d+1) M} {k R : ℝ} {Q : Sample P k R} {i : Fin Q.net.n}
  (A : Q.Window i)

/-- Equality of the wave quadratic forms on small ball averages. No
pointwise eigenfunction representative is prescribed by this assertion. -/
def Balls (T : ℝ) :=
  ∀ f : ℝ → ℝ, Edges.Test f T → Rapid f →
    ∀ x ∈ P.region, Q.net.ψ i x ≠ 0 →
      ∀ᶠ s in 𝓝[>] (0:ℝ), Q.spec.probe (Q.radius i) f x s =
        ⨍ y in Metric.closedBall (x,x) s, kernel (Q.radius i) A.depth A.ordinate f y

theorem measured_agreement {T : ℝ} (h : A.Balls T) : A.Matched T := by
  intro f hf hr
  let r := Q.radius i
  have ht : Patch.Spectrum.tail_sum P.region r f :=
    LocalCount.summable_mode Q.spec (Q.radius_pos i) (hf.decay hr)
  have hψ := (Q.net.smooth i).continuous
  have hb := Q.net.bound i
  refine ⟨Q.spec.spectral_integrable hψ hb ht hf.even,?_⟩
  rw [Q.spec.weighted_test hψ hb ht hf.even,← A.kernel_integral hr]
  have ho : ∀ z ∉ P.region, Q.net.ψ i z^2 * Q.spec.diagonalTest r f z = 0 := by
    intro z hz
    simp [Patch.Spectrum.diagonalTest,fun j => Q.spec.basis.off j z hz]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero ho]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem P.isOpen.measurableSet,
    ae_restrict_of_ae (Q.spec.probe_limit ht)] with z hz hv
  by_cases hs : Q.net.ψ i z = 0
  · simp [hs]
  apply congrArg (Q.net.ψ i z ^ 2 * ·)
  have hc := kernel_cont Q.spec.dim A.depth_cont A.ordinate_cont r hf.cont hr
  exact tendsto_nhds_unique ((hv hz).congr' (h f hf hr z hz hs)) (probe_continuous hc z)

end Stacks.Polytope.Sample.Window

namespace Stacks.Polytope
variable {d M : ℕ}

def BallPropagation (d : ℕ) : Prop :=
  ∃ T : ℝ, 0 < T ∧ ∀ {M : ℕ} {P : Body (d+1) M} {k R : ℝ}
    (Q : Sample P k R) (i : Fin Q.net.n) (A : Q.Window i), A.Balls T

theorem flat_of_balls (h : BallPropagation d) : FlatPropagation d := by
  obtain ⟨T,ht,H⟩ := h
  exact ⟨T,ht,fun Q i A => A.measured_agreement (H Q i A)⟩

theorem balls_weyl (hd : 1 ≤ d) (h : BallPropagation d) (hr : Reflections d M) :
    UniformWeyl (d+1) M := compared_weyl hd (flat_of_balls h) hr

theorem balls_three (hm : 4 ≤ M) (h : BallPropagation 2) (hr : Reflections 2 M)
    (tw : Stretch.PlanarCount) :
    UniformWeyl 3 M ∧ UniformGap M ∧ HighIndex M :=
  compared_three hm (flat_of_balls h) hr tw

end Stacks.Polytope
