-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Stacks.ProfileCore
public import Stacks.ProfileDecay
@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal ComplexConjugate FourierTransform
namespace Stacks.Radial
open Stationary
variable {R : ℝ} {s m : ℕ} {F G : ℂ → ℂ}


/-- The real-axis bounds needed for the inverse transform, including
polynomial moments in all ambient dimensions. -/
structure Fast (R : ℝ) (F : ℂ → ℂ) : Prop where
  entire : Differentiable ℂ F
  real : ∀ r : ℝ, (F r).im = 0
  growth : ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 0 ≤ a → ∀ z : ℂ,
    ‖F (a+z^2)‖ ≤ C * Real.exp (R*|z.im|)
  decay : ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 0 ≤ a → (1+a)^j * ‖F a‖ ≤ C

theorem fast {η : ℝ → ℝ} (h : Even.Test R η) (hr : 0 < R) :
    Fast R (variationF η) ∧ Fast R (variationG η) := by
  obtain ⟨C,hc,hu⟩ := variation_bound h hr
  obtain ⟨hf,hg⟩ := analytic_variations h
  have hd {A : ℂ → ℂ} (ha : ∀ z, ‖A z‖ ≤ measure η z)
      (he : Differentiable ℂ A) (hm : ∀ r : ℝ, (A r).im = 0) : Fast R A := by
    refine ⟨he,hm,⟨C,hc,fun a h' z => (ha _).trans (hu a h' z)⟩,fun j => ?_⟩
    obtain ⟨D,hD,hD'⟩ := rapid h hr j
    exact ⟨D,hD,fun a h' =>
      (mul_le_mul_of_nonneg_left (ha _) (by positivity : 0 ≤ (1+a)^j)).trans (hD' a h')⟩
  exact ⟨hd (fun _ => le_add_of_nonneg_right (norm_nonneg _)) hf (im_variationF_real η),
    hd (fun _ => le_add_of_nonneg_left (norm_nonneg _)) hg (im_variationG_real η)⟩

theorem Fast.bound (hf : Fast R F) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x a : ℝ, 0 ≤ x → x^2 ≤ a →
      (1+x)^j * ‖F a‖ ≤ C := by
  obtain ⟨D,hD,hd⟩ := hf.decay j
  refine ⟨2^j*D,by positivity,fun x a hx ha => ?_⟩
  have he : 1+x ≤ 2*(1+a) := by nlinarith [sq_nonneg (x-1)]
  refine le_trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) he j) (norm_nonneg _)) ?_
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hd _ ((sq_nonneg _).trans ha)) (by positivity)

theorem Fast.polynomial {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] (hf : Fast R F)
    {a : E → ℝ} (ha : Continuous a) (hl : ∀ x, ‖x‖^2 ≤ a x)
    (p : ℕ) :
    Integrable (fun x => (1+‖x‖)^p * ‖F (a x)‖) μ := by
  let j := Module.finrank ℝ E + 1
  have ht : (Module.finrank ℝ E : ℝ) < (j:ℝ) := Nat.cast_lt.mpr (by unfold j; omega)
  have hi : Integrable (fun x : E => (1+‖x‖)^(-(j:ℝ))) μ :=
    integrable_one_add_norm ht
  obtain ⟨C,hc,hb⟩ := hf.bound (j+p)
  have hF := hf.entire.continuous
  apply (hi.const_mul C).mono' (by fun_prop)
  refine ae_of_all _ fun x => ?_
  rw [Real.norm_of_nonneg (by positivity),Real.rpow_neg (by positivity),Real.rpow_natCast,
    ← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  have he := hb ‖x‖ _ (norm_nonneg _) (hl x)
  rw [pow_add] at he
  linarith only [he]

theorem Fast.squared {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] (hf : Fast R F)
    {a : E → ℝ} (ha : Continuous a) (hl : ∀ x, ‖x‖^2 ≤ a x) (p : ℕ) :
    Integrable (fun x => (1+‖x‖)^p * ‖F (a x)‖^2) μ := by
  obtain ⟨C,hc,hb⟩ := hf.decay 0
  have hF := hf.entire.continuous
  apply ((hf.polynomial ha hl p).mul_const C).mono' (by fun_prop)
  refine ae_of_all _ fun x => ?_
  have he := hb (a x) ((sq_nonneg _).trans (hl x))
  rw [pow_zero,one_mul] at he
  rw [Real.norm_of_nonneg (by positivity),sq,mul_assoc]
  gcongr

end Stacks.Radial
