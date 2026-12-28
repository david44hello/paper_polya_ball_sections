-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.OddBoxes
public import Stacks.OddConvolution

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Matrix

namespace Stacks.Odd


variable {L : ℕ} {T : ℝ}

/-- Matrix of classical derivatives of the threefold convolution. -/
def hankel (L : ℕ) (T : ℝ) : Matrix (Fin L) (Fin L) ℝ :=
  of fun a b => iteratedDeriv (a.val + b.val) (g L) T

def accumulated (L : ℕ) (T : ℝ) (b : Fin L) (x : ℝ) : ℝ :=
  ∫ y in Ioo 0 T, step x y * right L b y

theorem accumulated_eq (b : Fin L) {x : ℝ} (hx : x ∈ Ioo 0 T) :
    accumulated L T b x = primitive (jet L (-1) b) x :=
  integrate_step _ hx.1.le hx.2.le

theorem reflect_integral (f : ℝ → ℝ) (hT : 0 < T) :
    (∫ r in Ioo 0 T, f r) = ∫ x in Ioo 0 T, f (T - x) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hT.le, ← intervalIntegral.integral_of_le hT.le,
    intervalIntegral.integral_comp_sub_left, sub_self, sub_zero]

theorem hankel_eq_moments (L : ℕ) (hT : 0 < T) :
    hankel L T = moments (lineMeasure T) (left L T) (accumulated L T) := by
  ext a b
  change iteratedDeriv (a.val + b.val) (g L) T =
    ∫ x in Ioo 0 T, jet L 1 a (T - x) * accumulated L T b x
  rw [iteratedDeriv_g a.isLt b.isLt hT, split_cutoff L _ _ _ _ le_rfl,
    reflect_integral _ hT]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  rw [sub_sub_cancel, accumulated_eq b hx]

/-- Entry formula in terms of derivatives of the original kernels. -/
theorem entry_integral {a b : ℕ} (ha : a < L) (hb : b < L) (hT : 0 < T) :
    iteratedDeriv (a + b) (g L) T =
      ∫ x in Ioo 0 T, ∫ y in Ioo 0 T,
        iteratedDeriv a (phi L 1) (T - x) * step x y * iteratedDeriv b (phi L (-1)) y := by
  change hankel L T ⟨a, ha⟩ ⟨b, hb⟩ = _
  rw [hankel_eq_moments L hT]
  simp only [moments, of_apply, left, accumulated, right, lineMeasure]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
  rw [jet, ite_eq_left (sub_pos.mpr hx.2), jet, ite_eq_left hy.1, mul_assoc]

theorem inner_integrable (hT : 0 < T) (x : ℝ) (b : Fin L) :
    Integrable (fun y => step x y * right L b y) (lineMeasure T) := by
  rw [step_mul]
  exact (jet_integrableOn b.isLt (-1) hT).integrable.indicator measurableSet_Iio

theorem outer_integrable (hT : 0 < T) (a b : Fin L) :
    Integrable (fun x => left L T a x * accumulated L T b x) (lineMeasure T) := by
  have hi := (jet_reflected_integrableOn a.isLt 1 hT).mul_continuousOn_of_subset
    (continuous_primitive_jet b.isLt (-1)).continuousOn measurableSet_Ioo isCompact_Icc
    Ioo_subset_Icc_self
  apply hi.integrable.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [accumulated_eq b hx]
  rfl

/-- First application of Andréief, in the inner variables. -/
theorem density_integral_inner (hT : 0 < T) (x : Fin L → ℝ) :
    Integrable (density T x) (boxMeasure L T) ∧
    (∫ y, density T x y ∂boxMeasure L T) =
      orientation L * L.factorial * ((sample (left L T) x).det *
        (sample (accumulated L T) x).det) := by
  have hh := andreief (μ := lineMeasure T) (F := fun i => step (x i)) (G := right L)
    (fun i j => inner_integrable hT (x i) j)
  have he : moments (lineMeasure T) (fun i => step (x i)) (right L) =
      (sample (accumulated L T) x)ᵀ := rfl
  refine ⟨hh.1.const_mul _, ?_⟩
  unfold density
  rw [integral_const_mul]
  change _ * (∫ y, (sample (fun i => step (x i)) y).det * (sample (right L) y).det
    ∂cube L (lineMeasure T)) = _
  rw [hh.2, he, det_transpose]
  ring

/-- Second application of Andréief. Both integrations use the full cube,
which accounts for the two factorials. -/
theorem density_integral (L : ℕ) (hT : 0 < T) :
    Integrable (fun x => ∫ y, density T x y ∂boxMeasure L T) (boxMeasure L T) ∧
    (∫ x, ∫ y, density T x y ∂boxMeasure L T ∂boxMeasure L T) =
      (L.factorial : ℝ) ^ 2 * (orientation L * (hankel L T).det) := by
  have hh := andreief (μ := lineMeasure T) (F := left L T) (G := accumulated L T)
    (outer_integrable hT)
  simp_rw [fun x : Fin L → ℝ => (density_integral_inner hT x).2]
  refine ⟨hh.1.const_mul _, ?_⟩
  rw [integral_const_mul, hh.2, hankel_eq_moments L hT]
  ring

/-- Absolute integrability on the joint product space, in addition to
the two iterated integrals. -/
theorem density_integrable (L : ℕ) (hT : 0 < T) :
    Integrable (Function.uncurry (density (L := L) T))
      ((boxMeasure L T).prod (boxMeasure L T)) := by
  have hl : Integrable (fun x => (sample (left L T) x).det) (boxMeasure L T) :=
    (integrate_columns (μ := lineMeasure T) (fun i (_ : Fin L) => left L T i)
      (fun i _ => jet_reflected_integrableOn i.isLt 1 hT)).1
  have hr : Integrable (fun y => (sample (right L) y).det) (boxMeasure L T) :=
    (integrate_columns (μ := lineMeasure T) (fun i (_ : Fin L) => right L i)
      (fun i _ => jet_integrableOn i.isLt (-1) hT)).1
  have hi := (hl.mul_prod hr).bdd_mul (measurable_det_middle L).aestronglyMeasurable
    (Eventually.of_forall fun z => norm_det_middle_le z.1 z.2)
  apply (hi.const_mul (orientation L)).congr
  exact Eventually.of_forall fun z => by simp only [Function.uncurry, density]; ring

theorem density_integral_prod (L : ℕ) (hT : 0 < T) :
    (∫ z, density T z.1 z.2 ∂(boxMeasure L T).prod (boxMeasure L T)) =
      (L.factorial : ℝ) ^ 2 * (orientation L * (hankel L T).det) := by
  exact (integral_prod _ (density_integrable L hT)).trans (density_integral L hT).2

end Stacks.Odd

end
