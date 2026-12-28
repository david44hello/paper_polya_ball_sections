-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Stacks.Kernel

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology Real
open scoped ENNReal RealInnerProductSpace FourierTransform Convolution ContDiff
namespace Stacks.Causal
open Stationary
variable {R t : ℝ} {φ η f : ℝ → ℝ}


def test (φ : ℝ → ℝ) (x : ℝ) : ℂ := φ x

theorem transforms (h : Even.Test R φ) :
    Continuous (test φ) ∧ Integrable (test φ) ∧ Integrable (𝓕 (test φ)) := by
  have hs : HasCompactSupport (test φ) := h.compact.comp_left Complex.ofReal_zero
  let g : SchwartzMap ℝ ℂ := hs.toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (h.1.of_le (mod_cast le_top)))
  have hg := (𝓕 g : SchwartzMap ℝ ℂ).integrable (μ := volume)
  rw [SchwartzMap.fourier_coe] at hg
  exact ⟨g.continuous,g.integrable,hg⟩

theorem half_integral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} (hg : Integrable g) :
    (∫ x in Ioi (0:ℝ), g x) + (∫ x in Ioi (0:ℝ), g (-x)) = ∫ x, g x := by
  rw [integral_comp_neg_Ioi,neg_zero]
  simpa only [compl_Ioi] using integral_add_compl (s := Ioi (0:ℝ)) measurableSet_Ioi hg

theorem double {g : ℝ → ℝ} (hg : Integrable g) (he : ∀ x, g (-x) = g x) :
    2 * (∫ x in Ioi (0:ℝ), g x) = ∫ x, g x := by
  have h := half_integral hg
  simp_rw [he] at h
  rwa [two_mul]

theorem real_transform (h : Even.Test R φ) (k : ℝ) :
    (𝓕 (test φ) k).re = cosineTransform φ (2*π*k) := by
  rw [Real.fourier_eq']
  have hi : Integrable (fun x : ℝ =>
      Complex.exp ((-2*π*⟪x,k⟫:ℝ) * Complex.I) • test φ x) := by
    refine (transforms h).2.1.norm.mono' (by have := (transforms h).1; fun_prop) ?_
    refine ae_of_all _ fun x => ?_
    simp [Complex.norm_exp]
  refine (integral_re hi).symm.trans ?_
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [test,smul_eq_mul, RCLike.re_to_complex,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero,Complex.exp_ofReal_mul_I_re,Real.inner_apply]
  rw [show -2*π*(x*k) = -(2*π*k*x) by ring,Real.cos_neg]

theorem cosine_integrable (h : Even.Test R φ) : Integrable (cosineTransform φ) := by
  have hi := (transforms h).2.2.re.comp_smul (show (2*π)⁻¹ ≠ (0:ℝ) by positivity)
  refine hi.congr (ae_of_all _ fun k => ?_)
  change (𝓕 (test φ) ((2*π)⁻¹ * k)).re = _
  rw [real_transform h,mul_inv_cancel_left₀ (by positivity : (2:ℝ)*π ≠ 0)]

def invPart (φ : ℝ → ℝ) (x k : ℝ) : ℂ :=
  Complex.exp ((2*π*(k*x):ℝ) * Complex.I) * 𝓕 (test φ) k

theorem inversion (h : Even.Test R φ) (x : ℝ) :
    Integrable (fun k => (invPart φ x k).re) ∧ (∫ k, (invPart φ x k).re) = φ x := by
  obtain ⟨hc,hi,hF⟩ := transforms h
  have hb : Integrable (invPart φ x) := by
    have hm := hF.aestronglyMeasurable
    refine hF.norm.mono' (AEStronglyMeasurable.mul (by fun_prop) hm) ?_
    exact ae_of_all _ fun k => by simp [invPart,Complex.norm_exp]
  refine ⟨hb.re,?_⟩
  have he := congrFun (hc.fourierInv_fourier_eq hi hF) x
  rw [Real.fourierInv_eq'] at he
  simp only [Real.inner_apply,smul_eq_mul] at he
  change (∫ k, invPart φ x k) = test φ x at he
  change (∫ k, RCLike.re (invPart φ x k)) = _
  rw [integral_re hb,he]
  rfl

theorem cosine_inversion (h : Even.Test R φ) (x : ℝ) :
    (∫ k in Ioi (0:ℝ), Real.cos (k*x)*cosineTransform φ k) = π/2*(φ x + φ (-x)) := by
  let g := fun k : ℝ => Real.cos (k*x)*cosineTransform φ k
  have hg : Integrable g := by
    refine (cosine_integrable h).norm.mono' ?_ ?_
    · exact (show Continuous (fun k : ℝ => Real.cos (k*x)) by fun_prop).aestronglyMeasurable.mul
        (cosine_integrable h).aestronglyMeasurable
    · refine ae_of_all _ fun k => ?_
      unfold g
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (by
        rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  have he (k) : g (-k) = g k := by simp [g,cosineTransform]
  have hp (k : ℝ) : (invPart φ x k).re + (invPart φ (-x) k).re =
      2 * g (2*π*k) := by
    unfold g
    rw [← real_transform h]
    simp only [invPart,Complex.mul_re,Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, neg_mul, mul_neg,Real.cos_neg,Real.sin_neg]
    rw [show 2*π*(k*x) = 2*π*k*x by ring]
    ring
  obtain ⟨i₁,h₁⟩ := inversion h x
  obtain ⟨i₂,h₂⟩ := inversion h (-x)
  have hv : φ x + φ (-x) = 2 * (2*π)⁻¹ * ∫ k, g k := by
    rw [← h₁,← h₂,← integral_add i₁ i₂]
    simp_rw [hp]
    rw [integral_const_mul,Measure.integral_comp_mul_left,abs_of_pos (by positivity :
      0 < (2*π)⁻¹),smul_eq_mul,mul_assoc]
  change (∫ k in Ioi (0:ℝ), g k) = _
  rw [hv,← double hg he]
  field_simp

end Stacks.Causal
