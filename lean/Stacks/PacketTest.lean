-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PacketBound
public import Stacks.PacketWeak

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Edges Stacks.Patch.Spectrum Stacks.Packets Metric Stacks.Edges.Band
open scoped RealInnerProductSpace
namespace Stacks.Polytope.Sample
variable {d M : ℕ} {P : Body (d+1) M} {k R : ℝ} (Q : Sample P k R) (i : Fin Q.net.n)
open Window

def factorTest (x : Euc (d+1)) := (Q.test i x) ^ 2

theorem test_tsupport : tsupport (Q.test i) ⊆ closedBall 0 5 := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  rw [mem_closedBall,dist_zero_right]
  exact (Q.test_bound i hx).le

theorem factor_support : tsupport (Q.factorTest i) ⊆ closedBall 0 5 := by
  refine subset_trans (closure_mono ?_) (Q.test_tsupport i)
  intro x hx h
  exact hx (by simp [factorTest,h])

theorem factor_le (x) : |Q.factorTest i x| ≤ 1 := by
  rw [factorTest,abs_of_nonneg (sq_nonneg _)]
  exact Q.net.bound _ _

theorem test_lip {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ z, ‖z‖ ≤ 5 → ‖iteratedFDeriv ℝ 1 (Q.test i) z‖ ≤ C)
    (x y : Euc (d+1)) :
    |Q.factorTest i x - Q.factorTest i y| ≤ 2*C * dist x y := by
  have he (z) (_hz : z ∈ univ) : ‖fderiv ℝ (Q.test i) z‖ ≤ C := by
    by_cases hz : z ∈ tsupport (Q.test i)
    · rw [← norm_iteratedFDeriv_one]
      exact h z (by simpa only [mem_closedBall,dist_zero_right] using Q.test_tsupport i hz)
    rw [fderiv_of_notMem_tsupport ℝ hz,norm_zero]
    exact hc
  have hl := convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (Q.test_smooth i).differentiable (by simp) z) he (mem_univ y) (mem_univ x)
  rw [Real.norm_eq_abs,← dist_eq_norm] at hl
  have ht z : |Q.test i z| ≤ 1 := by
    have hh := Q.factor_le i z
    rw [factorTest,abs_of_nonneg (sq_nonneg _)] at hh
    exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩
  rw [factorTest,factorTest,sq_sub_sq,abs_mul,mul_assoc]
  exact mul_le_mul ((abs_add_le _ _).trans (by linarith [ht x,ht y])) hl
    (abs_nonneg _) zero_le_two

namespace Window
variable {Q i} (A : Q.Window i)

theorem table_bulk : (∫ x in (Q.table i).region, Q.factorTest i x) = A.V := by
  have he := (resize_integral (Q.net.c i) (Q.radius_pos i)
    (P.region.indicator (fun x => Q.net.ψ i x ^ 2)))
  rw [integral_indicator P.isOpen.measurableSet,A.bulk] at he
  have hp := mul_left_cancel₀ (pow_pos (Q.radius_pos i) (d+1)).ne' he
  rw [← integral_indicator (Q.table i).isOpen.measurableSet,V,← hp]
  refine integral_congr_ae (.of_forall fun x => ?_)
  change _ = P.region.indicator (fun z => Q.net.ψ i z ^ 2) (Q.net.point i x)
  by_cases hx : x ∈ (Q.table i).region
  · rw [indicator_of_mem hx,indicator_of_mem ((Q.table_region i x).mp hx)]
    rfl
  rw [indicator_of_notMem hx,indicator_of_notMem (mt (Q.table_region i x).mpr hx)]

end Window
end Stacks.Polytope.Sample
