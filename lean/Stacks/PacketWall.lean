-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PacketRegion
public import Stacks.PacketMajor

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Edges Stacks.Patch.Spectrum Stacks.Packets Metric Stacks.Edges.Band
open scoped RealInnerProductSpace
namespace Stacks.Polytope.Sample
variable {d M : ℕ} {P : Body (d+1) M} {k R : ℝ} (Q : Sample P k R) (i : Fin Q.net.n)
open Window

namespace Window
variable {Q i} (A : Q.Window i)

theorem diagonal_near {f : ℝ → ℝ} (hf : Edges.Test f (duration d)) (hr : Rapid f) :
    ∀ᵐ x, x ∈ P.region → dist x (Q.net.c i) ≤ 41/8 * Q.radius i →
      Q.spec.diagonalTest (Q.radius i) f x =
        kernel (Q.radius i) A.depth A.ordinate f (x,x) := by
  have hp := Q.radius_pos i
  have ht : tail_sum P.region (Q.radius i) f :=
    LocalCount.summable_mode Q.spec hp (hf.decay hr)
  have hK := kernel_cont Q.spec.dim A.depth_cont A.ordinate_cont (Q.radius i) hf.cont hr
  filter_upwards [Q.spec.probe_limit ht] with x hx hu hc
  obtain ⟨δ,hδ,hsub⟩ := Metric.isOpen_iff.mp P.isOpen x hu
  refine tendsto_nhds_unique ((hx hu).congr' ?_) (probe_continuous hK x)
  filter_upwards [Ioo_mem_nhdsGT (half_pos hδ),
    Ioo_mem_nhdsGT (by positivity : 0 < Q.radius i / 16)] with s hs hm
  have hi : closedBall x (2*s) ⊆ P.region :=
    (closedBall_subset_ball (by linarith [hs.2])).trans hsub
  apply Q.spec.ball_probe ht hK hs.1 hi
  intro v hv h
  apply A.test_form hv _ hf hr
  intro z hz
  exact Metric.mem_ball.mpr (by
    linarith [hm.2,mem_closedBall.mp (h hz),dist_triangle z x (Q.net.c i)])

include A in
theorem table_near {f : ℝ → ℝ} (hf : Edges.Test f (duration d)) (hr : Rapid f) :
    ∀ᵐ x, ‖x‖ ≤ 41/8 →
      (Q.localSpec i).diagonalTest 1 f x ≤
        (∫ ξ : Euc (d+1), 2 * |f ‖ξ‖|) / (2*π)^(d+1) := by
  have hp := Q.radius_pos i
  filter_upwards [Q.table_ae i (A.diagonal_near hf hr)] with x hx hu
  rw [Q.table_diag]
  by_cases hm : Q.net.point i x ∈ P.region
  swap
  · simp only [diagonalTest,fun j => Q.spec.basis.off j _ hm,
      zero_pow (by decide : 2 ≠ 0),mul_zero,tsum_zero]
    positivity
  rw [hx hm (by rw [Q.point_dist,mul_comm (41/8:ℝ)];exact mul_le_mul_of_nonneg_left hu hp.le),
    kernel,mul_pow (2*π),div_mul_eq_div_div, mul_div_cancel₀ _ (pow_pos hp _).ne']
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((hr.radial Q.spec.dim).abs.const_mul 2)
    (.of_forall fun ξ => ?_)
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_right (images_bound _ _ _ _ _) (abs_nonneg _)

end Window
end Stacks.Polytope.Sample
