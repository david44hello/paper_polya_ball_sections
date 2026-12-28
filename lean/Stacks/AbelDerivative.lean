-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.AbelConvex

@[expose] public section

noncomputable section
namespace Stacks.Abel

open MeasureTheory Filter Set Topology
open scoped ENNReal

variable {w g : ℝ → ℝ} {a b z : ℝ}

/-- Integrated derivative formula before rearranging the Abel kernel. -/
theorem Density.primitive (hw : Density w) (ha : 0 ≤ a) (hab : a ≤ b) :
    H w a - (∫ z in a..b, rate w z) = H w b := by
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo,
    ← H_sub hw.int hw.nonneg ha hab, sub_sub_cancel]

theorem Density.intervalIntegrable (hw : Density w) (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (rate w) volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr
    (kernel_integrable hw.int hw.nonneg ha hab).integral_prod_right

/-- The absolute continuity includes zero and holds across the cutoff. -/
theorem Density.absolutelyContinuous (hw : Density w) (ha : 0 ≤ a) (hab : a ≤ b) :
    AbsolutelyContinuousOnInterval (H w) a b := by
  have hi := (hw.intervalIntegrable ha hab).absolutelyContinuousOnInterval_intervalIntegral
    (c := a) (by simp)
  have hc : AbsolutelyContinuousOnInterval (fun _ => H w a) a b :=
    (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval
  apply (hc.sub hi).congr
  rw [uIcc_of_le hab]
  exact fun _ hz => hw.primitive ha hz.1

/-- A representative specified almost everywhere suffices for the
pointwise identity of the two Bochner integrals. -/
theorem rate_formula (he : ∀ᵐ s ∂volume.restrict (Ioo 0 1), √((1-s)/s) * w s = g s)
    (hz : z ∈ Ioo (0 : ℝ) 1) :
    rate w z = ∫ t in Ioo (0 : ℝ) 1, g ((1-z)*t+z) / (2 * √(1-t) * √t) := by
  have h : rate w z = rate (restored g) z := by
    apply integral_congr_ae
    filter_upwards [restored_ae he] with s hs
    simp only [kernel, hs]
  rw [h, rate_shift _ hz]
  exact setIntegral_congr_fun measurableSet_Ioo fun _ ht => shifted_restored _ hz ht

/-- Lebesgue differentiation on the open interval. We include the slice
integrability assertion to rule out a default integral value at a singular slice. -/
theorem Density.ae_derivative (hw : Density w) :
    ∀ᵐ z ∂volume.restrict (Ioo (0 : ℝ) 1),
      IntegrableOn (fun s => kernel w s z) (Ioo 0 1) ∧ HasDerivAt (H w) (-rate w z) z := by
  have hi := (hw.intervalIntegrable le_rfl zero_le_one).ae_hasDerivAt_integral
  rw [uIcc_of_le zero_le_one] at hi
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    (kernel_integrable hw.int hw.nonneg le_rfl zero_le_one).prod_left_ae,
    ae_restrict_of_ae hi] with z hz hz' hd
  have h := hd ⟨hz.1.le,hz.2.le⟩ 0 ⟨le_rfl,zero_le_one⟩
  refine ⟨hz', (h.const_sub (H w 0)).congr_of_eventuallyEq ?_⟩
  filter_upwards [Ioi_mem_nhds hz.1] with t ht
  exact (hw.primitive le_rfl (le_of_lt ht)).symm

theorem Density.abel_derivative (hw : Density w)
    (he : ∀ᵐ s ∂volume.restrict (Ioo 0 1), √((1-s)/s) * w s = g s) :
    ∀ᵐ z ∂volume.restrict (Ioo (0 : ℝ) 1),
      IntegrableOn (fun t => g ((1-z)*t+z) / (2 * √(1-t) * √t)) (Ioo 0 1) ∧
      -deriv (H w) z = ∫ t in Ioo (0 : ℝ) 1, g ((1-z)*t+z) / (2 * √(1-t) * √t) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hw.ae_derivative] with z hz hd
  refine ⟨?_, by rw [hd.2.deriv, neg_neg, rate_formula he hz]⟩
  have hi : IntegrableOn (fun s => kernel (restored g) s z) (Ioo 0 1) := by
    apply hd.1.congr_fun_ae
    filter_upwards [restored_ae he] with s hs
    simp only [kernel, hs]
  exact (shifted_integrable hz hi).congr_fun (fun _ ht => shifted_restored _ hz ht)
    measurableSet_Ioo

end Stacks.Abel
end
