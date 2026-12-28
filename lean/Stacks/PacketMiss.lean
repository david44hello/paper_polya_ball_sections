-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PacketInterior
public import Stacks.JointBound

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.FreeWave Stacks.Edges Stacks.Patch.Spectrum
open scoped RealInnerProductSpace FourierTransform
namespace Stacks.Packets
variable {d : ℕ} {D : Set (Euc d)} {k : ℝ} (S : Patch.Spectrum D k)
    {v : Euc d → ℝ} {f : ℝ → ℝ} {a : ℝ}

open Metric
variable {c w : Euc d} {δ : ℝ}

theorem defect_test (hv : v ∈ testFunctions univ) (t : ℝ) (w : Euc d) :
    Continuous (defect v t w) := by
  have h := hv.1.continuous
  have h' := ((start_moments hv).wave_smooth t).continuous
  unfold defect
  fun_prop

theorem miss (hs : tsupport v ⊆ closedBall c δ) (hw : ‖w‖ = 1) {t : ℝ}
    (ht : 2*δ < |t|) (x : Euc d) :
    2 * (v x * wave (FreeWave.start v) t x) = v x * defect v t w x := by
  by_cases hx : v x = 0
  · simp [hx]
  have hm := mem_closedBall.mp (hs (subset_tsupport _ hx))
  have he (y : Euc d) (hy : dist y x = |t|) : v y = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro h
    linarith [mem_closedBall.mp (hs h),dist_triangle y c x,dist_comm c x]
  have hn := he (x-t • w) (by rw [dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,hw,mul_one,Real.norm_eq_abs])
  have hp := he (x+t • w) (by simp [dist_eq_norm,norm_smul,hw])
  rw [defect,hn,hp]
  ring

theorem free_miss_bound (hv : v ∈ testFunctions univ) (hs : tsupport v ⊆ closedBall c δ)
    (hw : ‖w‖ = 1) {t : ℝ} (ht : 2*δ < |2*π*t|) :
    |2 * freeEcho v t| ≤ √((∫ x, v x ^ 2) * ∫ x, defect v (2*π*t) w x ^ 2) := by
  have hi : Integrable (fun x => |v x| ^ 2) := by
    simp only [sq_abs]
    exact (show MemLp v 2 from hv.1.continuous.memLp_of_hasCompactSupport hv.2.1).integrable_sq
  have hj : Integrable (fun x => |defect v (2*π*t) w x| ^ 2) := by
    simp only [sq_abs]
    exact defect_sq hv _ _
  have h := Joint.integral_mul_le_sqrt_mul_sq hv.1.continuous.abs.aestronglyMeasurable
    (defect_test hv _ _).abs.aestronglyMeasurable hi hj
  simp only [sq_abs] at h
  rw [free_echo hv,← integral_const_mul]
  simp_rw [miss hs hw ht]
  refine (abs_integral_le_integral_abs).trans ?_
  simpa only [abs_mul] using h

theorem free_miss (hv : v ∈ testFunctions univ) (hs : tsupport v ⊆ closedBall c δ)
    (hw : ‖w‖ = 1) {t : ℝ} (ht : 2*δ < |2*π*t|) {R : ℕ → ℝ}
    (hR : Tendsto R atTop atTop) (b : ℕ → ℝ) :
    Tendsto (fun j => freeEcho (pulse v (R j • w) (b j)) t) atTop (𝓝 0) := by
  have h := ((real_translation hv hR (w := fun _ => w) (fun _ => hw) (2*π*t) b).const_mul
    (∫ x, v x ^ 2)).sqrt
  rw [mul_zero,Real.sqrt_zero] at h
  apply squeeze_zero_norm _ h
  intro j
  rw [Real.norm_eq_abs]
  have hi : tsupport (pulse v (R j • w) (b j)) ⊆ closedBall c δ :=
    tsupport_mul_subset_right.trans hs
  have hp := free_miss_bound (pulse_test hv _ _) hi hw ht
  rw [abs_mul,abs_of_pos zero_lt_two] at hp
  refine le_trans (by linarith only [hp,abs_nonneg (freeEcho (pulse v (R j • w) (b j)) t)] :
    |freeEcho (pulse v (R j • w) (b j)) t| ≤
      √((∫ x, pulse v (R j • w) (b j) x ^ 2) *
        ∫ x, defect (pulse v (R j • w) (b j)) (2*π*t) w x ^ 2)) ?_
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (pulse_sq hv _ _)
    (integral_nonneg fun _ => sq_nonneg _))

end Stacks.Packets
