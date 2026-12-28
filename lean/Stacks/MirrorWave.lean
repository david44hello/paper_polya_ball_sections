-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.MirrorPlane
public import Stacks.WeakWall

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Stacks.FreeWave
open scoped RealInnerProductSpace ContDiff
namespace Stacks.Polytope.Body
variable {d M : ℕ} (P : Body d M) (j : Fin P.n)

variable {P j} {c x : Euc d} {r t : ℝ} {v : Euc d → ℝ}

/-- The extension is odd for all times, so the solution vanishes on
the whole reflecting hyperplane. -/
theorem wave_zero (P : Body d M) (j : Fin P.n) (v : Euc d → ℝ)
    (t : ℝ) (z : Euc d) (hz : ⟪P.normal j,z⟫ = P.offset j) :
    wave (start (P.oddExtension j v)) t z = 0 :=
  odd _ (P.mirrors.reflect j) (P.mirrors.shift j) t (P.image_odd j v)
    z (P.mirrors.fix_hit j hz)

set_option maxHeartbeats 600000 in
theorem short_support (hd : 1 ≤ d) (hv : v ∈ testFunctions P.region)
    (hc : c ∈ closure P.region) (hs : tsupport v ⊆ Metric.ball c (21/4*r))
    (ht : Real.sqrt d * |t| < r/4) (j : Fin P.n)
    {z : Euc d} (hz : z ∈ frontier P.region)
    (hm : z ∈ tsupport (wave (start (P.oddExtension j v)) t)) :
    z ∈ Metric.ball c (6*r) := by
  let B := Metric.closedBall c (11/2*r)
  have hh : tsupport (wave (start (P.oddExtension j v)) t) ⊆ B ∪ P.image j ⁻¹' B := by
    apply closure_minimal _ (Metric.isClosed_closedBall.union
      (Metric.isClosed_closedBall.preimage (P.image_isometry j).continuous))
    intro y hy
    by_contra hn
    change ¬ (y ∈ B ∨ P.image j y ∈ B) at hn
    apply hy
    apply zero_here (x := y) (t := t) hd (P.odd_test j hv)
    intro w hw
    have ha : v w = 0 := by
      refine image_eq_zero_of_notMem_tsupport fun h => hn (Or.inl (Metric.mem_closedBall.mpr ?_))
      linarith [Metric.mem_ball.mp (hs h),dist_triangle y w c,dist_comm y w]
    have hb : v (P.image j w) = 0 := by
      refine image_eq_zero_of_notMem_tsupport fun h => hn (Or.inr (Metric.mem_closedBall.mpr ?_))
      have h₁ := dist_triangle (P.image j y) (P.image j w) c
      rw [(P.image_isometry j).dist_eq,dist_comm y w] at h₁
      linarith [Metric.mem_ball.mp (hs h)]
    rw [oddExtension,ha,hb,sub_zero]
  have hle : dist z c ≤ 11/2*r := by
    rcases hh hm with h|h
    · exact Metric.mem_closedBall.mp h
    exact (P.nearer j hz.1 hc).trans (Metric.mem_closedBall.mp h)
  have hn : 0 ≤ Real.sqrt d * |t| := by positivity
  exact Metric.mem_ball.mpr (by linarith)

theorem solution {k a : ℝ} (S : Patch.Spectrum P.region k) (j : Fin P.n)
    (_hr : 0 < r) (hc : c ∈ closure P.region)
    (hw : ∀ z ∈ Metric.ball c (6*r), z ∈ P.region ↔ 0 < P.gap j z)
    (ha : Real.sqrt d * a ≤ r/4)
    (hv : v ∈ testFunctions P.region) (hs : tsupport v ⊆ Metric.ball c (21/4*r)) :
    LocalSolution S (P.oddExtension j v) a := by
  have hp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d from S.dim)
  intro t ht l
  refine weak_wall S l (wave_test S.dim (P.odd_test j hv) t)
    (P.unit j) (P.wave_zero j v t) ?_
  intro z hz hm
  have hn := (mul_lt_mul_of_pos_left ht (Real.sqrt_pos.mpr hp)).trans_le ha
  have h := short_support S.dim hv hc hs hn j hz hm
  have he : P.gap j z = 0 :=
    le_antisymm (not_lt.mp fun he => hz.2 (P.isOpen.interior_eq.symm.le ((hw _ h).mpr he)))
      (P.gap_closure j hz.1)
  exact (sub_eq_zero.mp he).symm

end Stacks.Polytope.Body
