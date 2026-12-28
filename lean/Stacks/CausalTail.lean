-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Stacks.Kernel
public import Stacks.CausalPowers
@[expose] public noncomputable section

open MeasureTheory Set Filter Topology Real
open scoped ENNReal RealInnerProductSpace FourierTransform Convolution ContDiff
namespace Stacks.Causal
open Stationary
variable {R t : ℝ} {φ η f : ℝ → ℝ}


theorem tail_continuous : Continuous Odd.tail := by
  have hc : Continuous (halfKernel id) := by
    rw [continuous_iff_continuousAt]
    intro x
    let M := |x|+1
    apply continuousAt_of_dominated
      (F := fun y t : ℝ => t * arcs t * Real.exp (-t*y))
      (μ := volume.restrict (Ioo (0:ℝ) 1))
      (bound := fun t => ‖arcs t‖ * Real.exp M)
    · exact Eventually.of_forall fun y => by unfold arcs; fun_prop
    · filter_upwards [continuous_abs.continuousAt.eventually
        (Iio_mem_nhds (show |x| < M by unfold M; linarith))] with y hy
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [norm_mul,norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le,Real.norm_of_nonneg ht.1.le]
      apply mul_le_mul (mul_le_of_le_one_left (norm_nonneg _) ht.2.le)
        (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (norm_nonneg _)
      calc
        _ ≤ |-t*y| := le_abs_self _
        _ = t*|y| := by rw [abs_mul,abs_neg,abs_of_pos ht.1]
        _ ≤ |y| := mul_le_of_le_one_left (abs_nonneg _) ht.2.le
        _ ≤ M := le_of_lt hy
    · exact arcs_int.1.norm.mul_const _
    · exact ae_of_all _ fun _ => by fun_prop
  have he : Odd.tail = fun x => (halfKernel id (-x) - halfKernel id |-x|)/π := by
    funext x
    change _ = (halfKernel id (-x) - halfKernel abs (-x))/π
    rw [halfKernel_diff,neg_neg,mul_div_cancel_left₀ _ Real.pi_pos.ne']
  rw [he]
  fun_prop

theorem fold_integrable (hr : 0 < R) (hf : Integrable f) (hs : Even.Supported R f)
    (h : Even.Test R φ) :
    Integrable (Function.uncurry fun t x : ℝ => Odd.tail t * (f (x-t) * φ x))
      (volume.prod volume) := by
  let g := fun t => (Icc (-(2*R)) (2*R)).indicator (fun _ => (1:ℝ)) t
  have hg : Integrable g := (integrableOn_const (by finiteness)).integrable_indicator
    measurableSet_Icc
  have hmp := measurePreserving_prod_sub (volume : Measure ℝ) (volume : Measure ℝ)
  have hh : Integrable (fun p : ℝ × ℝ => g p.1 * f (p.2-p.1)) (volume.prod volume) := by
    exact (hmp.integrable_comp (hg.mul_prod hf).aestronglyMeasurable).mpr (hg.mul_prod hf)
  obtain ⟨M,hM⟩ := (show IsCompact (tsupport φ) from h.compact).exists_bound_of_continuousOn
    h.1.continuous.continuousOn
  have hnonneg : 0 ≤ Real.sinh (2*R) := Real.sinh_nonneg_iff.mpr (by linarith)
  have hφ := h.1.continuous
  have ht := tail_continuous
  have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ => f (p.2-p.1)) (volume.prod volume) :=
    hf.aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_snd.comp hmp.quasiMeasurePreserving)
  refine (hh.norm.const_mul (Real.sinh (2*R)*max M 0)).mono' ?_ ?_
  · exact (ht.comp continuous_fst).aestronglyMeasurable.mul
      (hmeas.mul (hφ.comp continuous_snd).aestronglyMeasurable)
  filter_upwards [(Measure.quasiMeasurePreserving_snd.comp hmp.quasiMeasurePreserving).ae hs]
    with ⟨t,x⟩ hx
  change x-t ∉ Icc (-R) R → f (x-t) = 0 at hx
  change ‖Odd.tail t * (f (x-t)*φ x)‖ ≤ Real.sinh (2*R)*max M 0*‖g t * f (x-t)‖
  by_cases h1 : f (x-t) = 0
  · simp [h1]
  have hxt := not_not.mp (mt hx h1)
  by_cases h2 : φ x = 0
  · simp only [h2,mul_zero,norm_zero]
    exact mul_nonneg (mul_nonneg hnonneg (le_max_right _ _)) (norm_nonneg _)
  have htx := subset_tsupport φ h2
  have h3 := h.2 htx
  have hi : t ∈ Icc (-(2*R)) (2*R) :=
    ⟨by linarith [h3.1,hxt.2],by linarith [h3.2,hxt.1]⟩
  rw [show g t = 1 from indicator_of_mem hi _,one_mul,norm_mul,norm_mul,
    mul_comm ‖f (x-t)‖,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (Odd.norm_tail_le (by linarith) hi.2)
    ((hM _ htx).trans (le_max_left _ _)) (norm_nonneg _) hnonneg) (norm_nonneg _)

end Stacks.Causal
