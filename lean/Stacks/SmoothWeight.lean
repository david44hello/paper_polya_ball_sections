-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.SmoothWindow

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Edges Stacks.Packets
namespace Stacks.Edges.Band
variable (B : Band) {b T q : ℝ} {μ : Measure ℝ}

theorem tail_reverse (s : ℝ) : B.K.tail (-s) = 1-B.K.tail s := by
  have he : (∫ x in Ioi (-s), B.K.ρ (-x)) = ∫ x in Iio (- -s), B.K.ρ x := by
    rw [integral_comp_neg_Ioi,integral_Iic_eq_integral_Iio]
  simp only [B.even _,neg_neg] at he
  rw [Kernel.tail,Kernel.tail,integral_Ici_eq_integral_Ioi,he,← compl_Ici,
    setIntegral_compl measurableSet_Ici B.K.integrable,B.K.mass]

theorem tail_zero (b T : ℝ) : (∫ s, B.tailProfile b T s) = 0 := by
  have h (x) : B.tailProfile b T (-x) = -B.tailProfile b T x := by
    rw [tailProfile,tailProfile,mul_neg,mul_neg,B.tail_reverse,B.tail_reverse]
    ring
  have hh := integral_neg_eq_self (B.tailProfile b T) volume
  simp_rw [h,integral_neg] at hh
  linarith

theorem tail_coeff (d : ℕ) (b T : ℝ) : coefficient d (B.tailProfile b T) = 0 := by
  simp [coefficient,B.tail_zero]

theorem guard_coeff (d : ℕ) (hT : 0 < T) :
    coefficient d (B.guardProfile T) = coefficient d B.K.guard / T := by
  simp only [coefficient,guardProfile,Measure.integral_comp_mul_left B.K.guard T,
    abs_of_pos (inv_pos.mpr hT),smul_eq_mul,integral_const]
  ring

theorem guard_small (d : ℕ) :
    Tendsto (fun T => coefficient d (B.guardProfile T)) atTop (𝓝 0) :=
  (show Tendsto (fun t : ℝ => coefficient d B.K.guard / t) atTop (𝓝 0) from
    tendsto_const_nhds.div_atTop tendsto_id).congr' ((eventually_gt_atTop (0:ℝ)).mono
      fun _ h => (B.guard_coeff d h).symm)

theorem cost_smooth (hq : 0 < q) (ht : 0 < T) (ho : Integrable (B.K.smooth b q) μ)
    (hv : B.K.Valid T q μ) :
    |μ.real (Icc (-q) q) - ∫ s, B.K.smooth b q s ∂μ| ≤
      (∫ s, edges (B.guardProfile T) q s ∂μ) + |∫ s, edges (B.tailProfile b T) q s ∂μ| := by
  rw [← B.change_eq,← B.envelope_eq]
  unfold change
  rw [integral_sub hv.1 ho]
  exact (abs_sub_le _ (∫ s, B.K.smooth T q s ∂μ) _).trans
    (add_le_add_left (Kernel.desmooth hq.le ht hv) _)

end Stacks.Edges.Band
