-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Stacks.Kernel
public import Stacks.CausalEquation
@[expose] public noncomputable section

open MeasureTheory Set Filter Topology Real
open scoped ENNReal RealInnerProductSpace FourierTransform Convolution ContDiff
namespace Stacks.Causal
open Stationary
variable {R t : ℝ} {φ η f : ℝ → ℝ}


open Stacks.Even

theorem continuous_convolution (hf : Integrable f) (hs : Supported R f) (_hr : 0 < R) :
    Continuous (Odd.tail ⋆ f) := by
  have he : Odd.tail ⋆ f = fun x => ∫ y, Odd.tail (x-y)*f y := by
    funext x
    rw [convolution_lsmul_swap]
    rfl
  rw [he,continuous_iff_continuousAt]
  intro z
  let M := z+1+R
  let T := max 1 M
  have ht : 0 < T := zero_lt_one.trans_le (le_max_left _ _)
  apply continuousAt_of_dominated (bound := fun y => sinh T * ‖f y‖)
  · exact Eventually.of_forall fun x =>
      (tail_continuous.comp (continuous_const.sub continuous_id')).aestronglyMeasurable.mul
        hf.aestronglyMeasurable
  · filter_upwards [Iio_mem_nhds (lt_add_one z)] with x hx
    filter_upwards [hs.outside] with y hy
    by_cases h : y ∈ Ioo (-R) R
    · have hh : x-y ≤ T := le_trans (show x-y ≤ M by
        unfold M; linarith [h.1,show x < z+1 from hx]) (le_max_right _ _)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (Odd.norm_tail_le ht hh) (norm_nonneg _)
    · simp [hy h]
  · exact hf.norm.const_mul _
  · have := tail_continuous
    exact ae_of_all _ fun y => by fun_prop

theorem loc (hf : Integrable f) (hs : Supported R f) (hr : 0 < R) :
    LocallyIntegrable (applyJ f) :=
  hf.locallyIntegrable.add (continuous_convolution hf hs hr).locallyIntegrable

theorem zero_eq (hr : 0 < R) (hf : Integrable f) (hs : Supported R f)
    (he : Interior R 0 f) : ∀ᵐ x, x ∈ Ioo (-R) R → applyJ f x = 0 := by
  refine isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    ((loc hf hs hr).locallyIntegrableOn _) ?_
  intro φ hc _ ht
  simpa only [smul_eq_mul,mul_comm,op] using he φ ⟨hc,ht⟩

def shifted (R : ℝ) (f : ℝ → ℝ) (x : ℝ) := f (x-R)

theorem shifted_ae (R : ℝ) (f : ℝ → ℝ) : ∀ᵐ y, f y = shifted R f (y+R) :=
  ae_of_all _ fun y => by simp [shifted]

theorem shifted_int (R : ℝ) (hf : Integrable f) : Integrable (shifted R f) :=
  hf.comp_sub_right R

theorem shift_apply (R : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    applyJ (shifted R f) x = applyJ f (x-R) := by
  change f _ + (∫ y, Odd.tail y * f (x-y-R)) = f _ + ∫ y, Odd.tail y * f (x-R-y)
  simp_rw [show ∀ y : ℝ, x-y-R = x-R-y from fun y => by ring]

theorem shift_left (hs : Supported R f) :
    shifted R f =ᵐ[volume.restrict (Iio 0)] 0 := by
  change ∀ᵐ x ∂volume.restrict (Iio (0:ℝ)), shifted R f x = 0
  rw [ae_restrict_iff' measurableSet_Iio]
  filter_upwards [(measurePreserving_add_right volume (-R)).quasiMeasurePreserving.ae hs]
    with x hx hx'
  rw [← sub_eq_add_neg] at hx
  exact hx fun h => (not_le.mpr (show x < 0 from hx')) (by linarith [h.1])

theorem shift_zero (hr : 0 < R) (hf : Integrable f) (hs : Supported R f)
    (he : Interior R 0 f) :
    ∀ᵐ x ∂volume.restrict (Ioo 0 (2*R)), applyJ (shifted R f) x = 0 := by
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [(measurePreserving_add_right volume (-R)).quasiMeasurePreserving.ae
    (zero_eq hr hf hs he)] with x hx hx'
  rw [← sub_eq_add_neg] at hx
  rw [shift_apply]
  exact hx ⟨by linarith [hx'.1],by linarith [hx'.2]⟩

/-- Odd order zero, including the reflected convolution step. -/
theorem order_zero (hr : 0 < R) (hf : Integrable f) (hs : Supported R f)
    (he : ∀ η, Test R η → kernelPairing (-(1:ℝ)/2) (lineConv f η) = 0) :
    ∀ᵐ x, f x = 0 := by
  have hi : Interior R 0 f := equation hr hf hs 0 (by simpa [neg_div] using he)
  have hh := Odd.causal_zero (by positivity : 0 < 2*R)
    (shifted_int R hf).integrableOn (shift_left hs) (shift_zero hr hf hs hi)
  have hz := (ae_restrict_iff' measurableSet_Ioo).mp hh
  apply hs.global_zero
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [shifted_ae R f,(measurePreserving_add_right volume R).quasiMeasurePreserving.ae hz]
    with x hx hx' hi'
  exact hx.trans (hx' ⟨by linarith [hi'.1],by linarith [hi'.2]⟩)

end Stacks.Causal
