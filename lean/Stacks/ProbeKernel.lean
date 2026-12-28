-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.EdgeRadial
public import Stacks.Core

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Metric Real
open scoped RealInnerProductSpace
namespace Stacks.Edges
variable {d : ℕ} {R r : ℝ} {f : ℝ → ℝ}

/-- The direct plane wave and its reflection across a supporting
hyperplane. Depth is measured in units of r. -/
def images (r : ℝ) (depth axis : Euc d → ℝ) (p : Euc d × Euc d) (ξ : Euc d) :=
  let t := ⟪ξ,p.1 - p.2⟫ / r
  Real.cos t - Real.cos (t + 2 * depth p.2 * axis ξ)

theorem images_cont {depth axis : Euc d → ℝ} (h : Continuous depth) (ha : Continuous axis)
    (r : ℝ) : Continuous (fun p : (Euc d × Euc d) × Euc d => images r depth axis p.1 p.2) := by
  unfold images
  fun_prop

theorem images_bound (r : ℝ) (depth axis : Euc d → ℝ) (p : Euc d × Euc d) (ξ : Euc d) :
    |images r depth axis p ξ| ≤ 2 := by
  unfold images
  exact (abs_sub _ _).trans ((add_le_add (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)).trans_eq
    (by norm_num))

def kernel (r : ℝ) (depth axis : Euc d → ℝ) (f : ℝ → ℝ) (p : Euc d × Euc d) :=
  (∫ ξ, images r depth axis p ξ * f ‖ξ‖) / ((2*π*r)^d)

theorem kernel_cont (hd : 1 ≤ d) {depth axis : Euc d → ℝ}
    (h : Continuous depth) (ha : Continuous axis) (r : ℝ) (hc : Continuous f) (hr : Rapid f) :
    Continuous (kernel r depth axis f) := by
  unfold kernel
  refine Continuous.div_const (continuous_of_dominated (bound := fun ξ : Euc d => 2 * |f ‖ξ‖|)
    (fun p => ?_) (fun p => .of_forall fun ξ => ?_)
      ((hr.radial hd).abs.const_mul _) (.of_forall fun ξ => ?_)) _
  · exact (((images_cont h ha r).comp (continuous_const.prodMk continuous_id)).mul
      (hc.comp continuous_norm)).aestronglyMeasurable
  · rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_right (images_bound _ _ _ _ _) (abs_nonneg _)
  exact ((images_cont h ha r).comp (continuous_id.prodMk continuous_const)).mul continuous_const

theorem probe_continuous {K : Euc d × Euc d → ℝ} (hc : Continuous K) (x : Euc d) :
    Tendsto (fun s : ℝ => ⨍ y in closedBall (x,x) s, K y) (𝓝[>] 0) (𝓝 (K (x,x))) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := (x,x))) (ε/2) (half_pos he)
  filter_upwards [Ioo_mem_nhdsGT hδ] with s hs
  let B := closedBall (x,x) s
  have hb : volume B ≠ 0 := (measure_closedBall_pos volume (x,x) hs.1).ne'
  have ht : volume B ≠ ⊤ := isBounded_closedBall.measure_lt_top.ne
  have hp : 0 < volume.real B := ENNReal.toReal_pos hb ht
  have hi : IntegrableOn K B := hc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hm : (⨍ y in B, K y) - K (x,x) =
      (volume.real B)⁻¹ * ∫ y in B, K y - K (x,x) := by
    rw [setAverage_eq,smul_eq_mul,integral_sub hi (integrableOn_const ht),
      setIntegral_const,smul_eq_mul,mul_sub,inv_mul_cancel_left₀ hp.ne']
  rw [dist_eq_norm,hm,norm_mul,Real.norm_of_nonneg (inv_pos.mpr hp).le]
  have hl : ‖∫ y in B, K y - K (x,x)‖ ≤ ε/2 * volume.real B :=
    norm_setIntegral_le_of_norm_le_const ht.lt_top fun y hy => by
      rw [← dist_eq_norm]
      exact (h ((mem_closedBall.mp hy).trans_lt hs.2)).le
  rw [inv_mul_lt_iff₀ hp]
  exact hl.trans_lt (by rw [mul_comm]; exact mul_lt_mul_of_pos_left (half_lt_self he) hp)

end Stacks.Edges
