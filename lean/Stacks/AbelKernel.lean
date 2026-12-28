-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core

@[expose] public section

noncomputable section
namespace Stacks.Abel

open MeasureTheory Filter Set Topology
open scoped ENNReal

variable {a b s z : ℝ} {w : ℝ → ℝ}

/-- The density is only used on the open unit interval. In particular the
antitone representative need have no finite limit at the lower endpoint. -/
structure Density (w : ℝ → ℝ) : Prop where
  int : IntegrableOn w (Ioo 0 1)
  nonneg : ∀ᵐ s ∂volume.restrict (Ioo 0 1), 0 ≤ w s
  rep : ∃ g : ℝ → ℝ, AntitoneOn g (Ioo 0 1) ∧
    ∀ᵐ s ∂volume.restrict (Ioo 0 1), √((1-s)/s) * w s = g s

/-- Real square root vanishes on negative arguments. -/
def H (w : ℝ → ℝ) (z : ℝ) := ∫ s in Ioo (0 : ℝ) 1, w s * √(1 - z/s)

def kernel (w : ℝ → ℝ) (s z : ℝ) := w s / (2 * √s) * (√(s-z))⁻¹

def rate (w : ℝ → ℝ) (z : ℝ) := ∫ s in Ioo (0 : ℝ) 1, kernel w s z

theorem inv_sqrt_primitive (t : ℝ) :
    IntervalIntegrable (fun x => (√x)⁻¹) volume 0 t ∧
      (∫ x in (0 : ℝ)..t, (√x)⁻¹) = 2 * √t := by
  rcases le_total t 0 with ht | ht
  · have he : EqOn (fun x : ℝ => (0 : ℝ)) (fun x => (√x)⁻¹) (uIcc 0 t) := by
      rw [uIcc_of_ge ht]
      intro x hx
      simp [Real.sqrt_eq_zero_of_nonpos hx.2]
    refine ⟨IntervalIntegrable.congr (he.mono uIoc_subset_uIcc) intervalIntegrable_const, ?_⟩
    rw [← intervalIntegral.integral_congr he, Real.sqrt_eq_zero_of_nonpos ht]
    simp
  have he : EqOn (fun x : ℝ => x ^ (-(1/2) : ℝ)) (fun x => (√x)⁻¹) (uIcc 0 t) := by
    rw [uIcc_of_le ht]
    intro x hx
    simp only [Real.rpow_neg hx.1, Real.sqrt_eq_rpow]
  refine ⟨IntervalIntegrable.congr (he.mono uIoc_subset_uIcc)
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num)), ?_⟩
  rw [← intervalIntegral.integral_congr he, integral_rpow (.inl (by norm_num)),
    show (-(1/2) + 1 : ℝ) = 1/2 by norm_num, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    Real.sqrt_zero]
  ring

theorem kernel_interval (hs : 0 < s) (hab : a ≤ b) :
    IntegrableOn (kernel w s) (Ioo a b) ∧
    (∫ z in Ioo a b, kernel w s z) =
      w s * √(1 - a/s) - w s * √(1 - b/s) := by
  obtain ⟨ha, ea⟩ := inv_sqrt_primitive (s-a)
  obtain ⟨hb, eb⟩ := inv_sqrt_primitive (s-b)
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp ?_, ?_⟩
  · have hi := (ha.symm.trans hb).comp_sub_left s
    rw [sub_sub_cancel, sub_sub_cancel] at hi
    exact hi.const_mul _
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]
    unfold kernel
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_left
      (fun x => (√x)⁻¹), ← intervalIntegral.integral_interval_sub_left ha hb, ea, eb,
      show 1 - a/s = (s-a)/s by rw [sub_div, div_self hs.ne'],
      show 1 - b/s = (s-b)/s by rw [sub_div, div_self hs.ne'],
      Real.sqrt_div' _ hs.le, Real.sqrt_div' _ hs.le]
    ring

theorem column_bound (ha : 0 ≤ a) (hs : 0 < s) :
    ‖w s * √(1 - a/s)‖ ≤ ‖w s‖ := by
  rw [norm_mul, Real.norm_eq_abs (√_), abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_of_le_one_right (norm_nonneg _) (Real.sqrt_le_one.mpr
    (sub_le_self _ (div_nonneg ha hs.le)))

theorem column_integrable (hw : IntegrableOn w (Ioo 0 1)) (ha : 0 ≤ a) :
    IntegrableOn (fun s => w s * √(1 - a/s)) (Ioo 0 1) := by
  apply hw.integrable.norm.mono'
    (hw.aestronglyMeasurable.mul (Measurable.aestronglyMeasurable (by fun_prop)))
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  exact column_bound ha hs.1

theorem H_continuous (hw : IntegrableOn w (Ioo 0 1)) : ContinuousOn (H w) (Ici 0) := by
  apply continuousOn_of_dominated (F := fun z s => w s * √(1 - z/s))
    (fun z hz => (column_integrable hw hz).aestronglyMeasurable) _ hw.integrable.norm
  · exact Eventually.of_forall fun s => by fun_prop
  · intro z hz
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact column_bound hz hs.1

theorem kernel_nonneg (hw : 0 ≤ w s) (z : ℝ) : 0 ≤ kernel w s z := by
  unfold kernel
  positivity

/-- Fubini on the entire interval, including intervals starting at zero
or crossing the cutoff. No boundedness of the density is needed. -/
theorem kernel_integrable (hw : IntegrableOn w (Ioo 0 1))
    (hn : ∀ᵐ s ∂volume.restrict (Ioo 0 1), 0 ≤ w s) (ha : 0 ≤ a) (hab : a ≤ b) :
    Integrable (Function.uncurry (kernel w))
      ((volume.restrict (Ioo 0 1)).prod (volume.restrict (Ioo a b))) := by
  rw [integrable_prod_iff]
  · constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact (kernel_interval hs.1 hab).1
    · apply ((column_integrable hw ha).integrable.sub
        (column_integrable hw (ha.trans hab)).integrable).congr
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hn] with s hs hs'
      simp only [Pi.sub_apply, Function.uncurry, Real.norm_eq_abs,
        abs_of_nonneg (kernel_nonneg hs' _), (kernel_interval (w := w) hs.1 hab).2]
  · change AEStronglyMeasurable (fun z : ℝ × ℝ => w z.1 / (2 * √z.1) * (√(z.1 - z.2))⁻¹)
      ((volume.restrict (Ioo 0 1)).prod (volume.restrict (Ioo a b)))
    simp only [div_eq_mul_inv]
    exact ((hw.aestronglyMeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst).mul
        (Measurable.aestronglyMeasurable (by fun_prop))).mul
          (Measurable.aestronglyMeasurable (by fun_prop))

theorem H_sub (hw : IntegrableOn w (Ioo 0 1))
    (hn : ∀ᵐ s ∂volume.restrict (Ioo 0 1), 0 ≤ w s) (ha : 0 ≤ a) (hab : a ≤ b) :
    H w a - H w b = ∫ z in Ioo a b, rate w z := by
  unfold H rate
  rw [integral_sub (column_integrable hw ha) (column_integrable hw (ha.trans hab)) |>.symm,
    ← integral_integral_swap (kernel_integrable hw hn ha hab)]
  exact setIntegral_congr_fun measurableSet_Ioo fun s hs => (kernel_interval hs.1 hab).2.symm

theorem H_cutoff (w : ℝ → ℝ) (hz : 1 ≤ z) : H w z = 0 := by
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro s hs
  have ht := (one_le_div hs.1).mpr (hs.2.le.trans hz)
  simp [Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr ht)]

theorem Density.H_nonneg (hw : Density w) (z : ℝ) : 0 ≤ H w z := by
  apply integral_nonneg_of_ae
  filter_upwards [hw.nonneg] with s hs
  exact mul_nonneg hs (Real.sqrt_nonneg _)

end Stacks.Abel
end
