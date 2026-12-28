-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PolyGrid

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Stacks.Slabs
open scoped RealInnerProductSpace ContDiff
namespace Stacks.Polytope.Sample
variable {d M : ℕ} {P : Body (d+1) M} {k R : ℝ} (Q : Sample P k R) (i : Fin Q.net.n)

def radius := Q.H.radii (Q.net.c i)
def test := Q.net.ψ i ∘ Q.net.point i

theorem radius_pos : 0 < Q.radius i := Q.net.pos i

theorem radius_eq : Q.radius i = shrinkFactor R * Q.patches.g i := rfl

theorem test_smooth : ContDiff ℝ ∞ (Q.test i) :=
  (Q.net.smooth i).comp (by unfold Patch.Net.point; fun_prop)

theorem point_dist (u : Euc (d+1)) :
    dist (Q.net.point i u) (Q.net.c i) = Q.radius i * ‖u‖ := by
  rw [Patch.Net.point,dist_eq_norm,add_sub_cancel_left,norm_smul,
    Real.norm_of_nonneg (Q.net.pos i).le]
  rfl

theorem test_mem {u : Euc (d+1)} (hu : Q.test i u ≠ 0) :
    Q.net.point i u ∈ Metric.ball (Q.net.c i) (5 * Q.radius i) :=
  Q.net.support i (subset_tsupport _ hu)

theorem test_bound {u : Euc (d+1)} (hu : Q.test i u ≠ 0) : ‖u‖ < 5 := by
  have h := Metric.mem_ball.mp (Q.test_mem i hu)
  rw [Q.point_dist,mul_comm 5] at h
  exact lt_of_mul_lt_mul_left h (Q.radius_pos i).le

/-- An independent wall on the enlarged ball. A support entirely in
the interior can use the same formula with a distant wall. -/
structure Window where
  j : Fin P.n
  wall : ∀ z ∈ Metric.ball (Q.net.c i) (6 * Q.radius i),
    z ∈ P.region ↔ 0 < P.gap j z
  F : Chart d
  axis : ∀ u, height F u = ⟪-P.normal j,u⟫

theorem window {l : Fin M} (h : ∀ z ∈ Metric.ball (Q.net.c i) (6 * Q.radius i),
    z ∈ P.region ↔ ⟪Q.H.walls l,Q.H.origin z⟫ < 1) : Nonempty (Q.Window i) := by
  let j := Position.label (P := P) l
  obtain ⟨F,hF⟩ := chart_of_unit (show ‖-P.normal j‖ = 1 by rw [norm_neg,P.unit])
  refine ⟨j,fun z hz => (h z hz).trans ?_,F,hF⟩
  have he := Q.H.test j (Q.H.origin z)
  change _ ↔ ⟪P.normal j,Q.H.forward (Q.H.origin z)⟫ < _ at he
  rw [Q.H.returned] at he
  exact he.trans sub_pos.symm

namespace Window
variable {Q i} (A : Q.Window i)

def a := P.gap A.j (Q.net.c i) / Q.radius i

def W (t : ℝ) := ∫ x : Euc d, Q.test i (Slabs.join A.F (x,t-A.a)) ^ 2

theorem W_nonneg (t : ℝ) : 0 ≤ A.W t := integral_nonneg fun _ => sq_nonneg _

theorem gap (u : Euc (d+1)) :
    P.gap A.j (Q.net.point i u) = Q.radius i * (height A.F u + A.a) := by
  rw [A.axis,inner_neg_left,a,mul_add,mul_div_cancel₀ _ (Q.radius_pos i).ne',
    Body.gap,Body.gap,Patch.Net.point,inner_add_right,real_inner_smul_right]
  unfold radius
  ring

theorem on_support {u : Euc (d+1)} (hu : Q.test i u ≠ 0) :
    Q.net.point i u ∈ P.region ↔ 0 < height A.F u + A.a := by
  have h := Q.test_mem i hu
  rw [A.wall _ (Metric.ball_subset_ball (by linarith [Q.radius_pos i] :
    5 * Q.radius i ≤ 6 * Q.radius i) h), A.gap, mul_pos_iff_of_pos_left (Q.radius_pos i)]

theorem one_layer {t : ℝ} (ht : t < Q.radius i) {u : Euc (d+1)} (hu : Q.test i u ≠ 0) :
    Q.net.point i u ∈ P.layer t ↔ height A.F u + A.a ∈ Ioc 0 (t / Q.radius i) := by
  have he : height A.F u + A.a ≤ t / Q.radius i ↔ P.gap A.j (Q.net.point i u) ≤ t := by
    rw [le_div_iff₀ (Q.radius_pos i),mul_comm,A.gap]
  rw [mem_Ioc,he,← A.on_support hu]
  let z := Q.net.point i u
  change z ∈ P.layer t ↔ z ∈ P.region ∧ P.gap A.j z ≤ t
  refine ⟨?_,fun h => ⟨h.1,A.j,h.2⟩⟩
  rintro ⟨hz,j,hj⟩
  have hp : 0 < P.gap j z := P.mem_region.mp hz j
  let y := z + P.gap j z • P.normal j
  have hdist : dist y z = P.gap j z := by
    rw [dist_eq_norm,show y-z = P.gap j z • P.normal j by unfold y; abel,
      norm_smul,P.unit,mul_one,Real.norm_of_nonneg hp.le]
  have hy : y ∈ Metric.ball (Q.net.c i) (6 * Q.radius i) := by
    apply Metric.mem_ball.mpr
    have h : dist z (Q.net.c i) < 5 * Q.radius i := Metric.mem_ball.mp (Q.test_mem i hu)
    linarith [dist_triangle y z (Q.net.c i)]
  have hnot : y ∉ P.region := by
    intro hm
    have h := hm j
    unfold y at h
    rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,P.unit] at h
    unfold Body.gap at h
    linarith
  have h₁ := not_lt.mp (mt (A.wall _ hy).mpr hnot)
  have h₂ := (le_abs_self _).trans (abs_real_inner_le_norm (P.normal A.j) (y-z))
  rw [P.unit,one_mul,inner_sub_right,← dist_eq_norm,hdist] at h₂
  refine ⟨hz,?_⟩
  unfold Body.gap at h₁ ⊢
  linarith

end Window
end Stacks.Polytope.Sample
