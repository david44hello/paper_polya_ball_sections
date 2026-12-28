-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis

@[expose] public noncomputable section

open Real MeasureTheory Set Filter Topology
open scoped ContDiff FourierTransform RealInnerProductSpace

namespace Stacks.WallCos

/-- Half-line cosine transform with frequency `2 * u`. -/
def transform (W : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), W t * Real.cos (2 * t * u)

variable {W : ℝ → ℝ}

private theorem abs_transform_le (hi : Integrable W) (u : ℝ) :
    |transform W u| ≤ ∫ t, |W t| := by
  rw [← Real.norm_eq_abs]
  refine le_trans ?_ (setIntegral_le_integral (s := Ioi (0 : ℝ)) hi.abs
    (ae_of_all _ fun t => abs_nonneg (W t)))
  apply norm_integral_le_of_norm_le hi.abs.integrableOn
  refine ae_of_all _ fun t => ?_
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

/-- The two integrations by parts are combined into the derivative of a single
compactly supported function. The endpoint at zero contributes `-deriv W 0`. -/
theorem transform_deriv_deriv (hw : ContDiff ℝ ∞ W) (hs : HasCompactSupport W) (u : ℝ) :
    transform (deriv (deriv W)) u + 4 * u ^ 2 * transform W u = -deriv W 0 := by
  obtain ⟨hd, hw'⟩ := contDiff_infty_iff_deriv.mp hw
  obtain ⟨hd', hw''⟩ := contDiff_infty_iff_deriv.mp hw'
  let F (t : ℝ) := deriv W t * Real.cos (2 * t * u) + W t * (2 * u * Real.sin (2 * t * u))
  have hF : ContDiff ℝ ∞ F := by unfold F; fun_prop
  have hK : HasCompactSupport F :=
    (hs.deriv.mul_right (f' := fun t => Real.cos (2 * t * u))).add
      (hs.mul_right (f' := fun t => 2 * u * Real.sin (2 * t * u)))
  have hD (t : ℝ) : deriv F t =
      deriv (deriv W) t * Real.cos (2 * t * u) + 4 * u ^ 2 * (W t * Real.cos (2 * t * u)) := by
    have ha := ((hasDerivAt_id' t).const_mul 2).mul_const u
    have h := ((hd' t).hasDerivAt.mul ha.cos).add
      ((hd t).hasDerivAt.mul (ha.sin.const_mul (2 * u)))
    refine h.deriv.trans ?_
    ring
  have hi {f : ℝ → ℝ} (hc : Continuous f) (hk : HasCompactSupport f) :
      Integrable (fun t => f t * Real.cos (2 * t * u)) :=
    (hc.mul (by fun_prop)).integrable_of_hasCompactSupport hk.mul_right
  have he := hK.integral_Ioi_deriv_eq (hF.of_le (by simp)) 0
  simp_rw [hD] at he
  rw [integral_add (hi hw''.continuous hs.deriv.deriv).integrableOn
    ((hi hw.continuous hs).const_mul _).integrableOn, integral_const_mul] at he
  simpa only [F, mul_zero, zero_mul, Real.cos_zero, Real.sin_zero, mul_one, add_zero,
    transform] using he

/-- A uniform bound using only the two whole-line L¹ norms and the initial slope. -/
theorem transform_bound (hw : ContDiff ℝ ∞ W) (hs : HasCompactSupport W) (u : ℝ) :
    |transform W u| ≤ ((∫ t, |W t|) +
      (|deriv W 0| + ∫ t, |deriv (deriv W) t|) / 4) / (1 + u ^ 2) := by
  have hw'' := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hw).2).2
  have h₀ := abs_transform_le (hw.continuous.integrable_of_hasCompactSupport hs) u
  have h₂ := abs_transform_le (hw''.continuous.integrable_of_hasCompactSupport hs.deriv.deriv) u
  have h := transform_deriv_deriv hw hs u
  have h₁ : |4 * u ^ 2 * transform W u| ≤ |deriv W 0| + |transform (deriv (deriv W)) u| := by
    rw [show 4 * u ^ 2 * transform W u =
      -deriv W 0 - transform (deriv (deriv W)) u by linarith only [h]]
    simpa only [abs_neg] using abs_sub (-deriv W 0) (transform (deriv (deriv W)) u)
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 * u ^ 2)] at h₁
  apply (le_div_iff₀ (by positivity : 0 < 1 + u ^ 2)).mpr
  linarith only [h₀, h₁, h₂]

private theorem integrable_of_bound (hw : Continuous W) {C : ℝ}
    (h : ∀ u, |transform W u| ≤ C / (1 + u ^ 2)) : Integrable (transform W) := by
  have hc : Continuous (fun p : ℝ × ℝ => W p.2 * Real.cos (2 * p.2 * p.1)) := by fun_prop
  have hm : StronglyMeasurable (transform W) :=
    hc.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))
  apply (integrable_inv_one_add_sq.const_mul C).mono' hm.aestronglyMeasurable
  exact ae_of_all _ fun u => by simpa only [Real.norm_eq_abs, div_eq_mul_inv] using h u

private theorem even_integrable (hw : Continuous W) (hi : Integrable W) :
    Integrable (fun t : ℝ => W |t|) := by
  refine (hi.norm.add hi.comp_neg.norm).mono'
    (hw.comp continuous_abs).aestronglyMeasurable (ae_of_all _ fun t => ?_)
  change ‖W |t|‖ ≤ ‖W t‖ + ‖W (-t)‖
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    exact le_add_of_nonneg_right (norm_nonneg _)
  · rw [abs_of_nonpos ht]
    exact le_add_of_nonneg_left (norm_nonneg _)

private theorem fold_integral {f : ℝ → ℂ} (hf : Integrable f) :
    (∫ t, f t) = ∫ t in Ioi (0 : ℝ), f t + f (-t) := by
  rw [integral_add hf.integrableOn hf.comp_neg.integrableOn, integral_comp_neg_Ioi, neg_zero]
  simpa only [compl_Ioi] using
    (integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi hf).symm

/-- Pair the positive and negative half-lines in the Fourier integral. -/
private theorem fourier_even (hw : Continuous W)
    (hi : Integrable (fun t : ℝ => (W |t| : ℂ))) (x : ℝ) :
    𝓕 (fun t : ℝ => (W |t| : ℂ)) x = ↑(2 * transform W (π * x)) := by
  let f (t : ℝ) := Complex.exp ((-2 * π * ⟪t, x⟫ : ℝ) * Complex.I) • (W |t| : ℂ)
  have hf : Integrable f := by
    refine hi.norm.mono' (by unfold f; fun_prop) (ae_of_all _ fun t => ?_)
    simp [f, Complex.norm_exp]
  rw [Real.fourier_eq', fold_integral hf, transform, ← integral_const_mul,
    ← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  simp only [f, smul_eq_mul, abs_neg, abs_of_pos (mem_Ioi.mp ht), Real.inner_apply]
  rw [show -2 * π * (t * x) = -(2 * t * (π * x)) by ring,
    show -2 * π * (-t * x) = 2 * t * (π * x) by ring]
  apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg] <;> ring

/-- Inversion at zero only requires continuity and integrability of the even
extension and integrability of its Fourier transform. -/
private theorem integral_transform (hw : Continuous W) (hi : Integrable W)
    (ht : Integrable (transform W)) :
    (∫ u, transform W u) = Real.pi / 2 * W 0 := by
  let f (t : ℝ) : ℂ := W |t|
  have hc : Continuous f := by unfold f; fun_prop
  have hf : Integrable f := (even_integrable hw hi).ofReal
  have hF : 𝓕 f = fun x : ℝ => ((2 * transform W (π * x) : ℝ) : ℂ) :=
    funext (fourier_even hw hf)
  have hFi : Integrable (𝓕 f) := by
    rw [hF]
    exact ((ht.comp_smul Real.pi_ne_zero).const_mul 2).ofReal
  have he := congrFun (hc.fourierInv_fourier_eq hf hFi) 0
  rw [Real.fourierInv_eq', hF] at he
  simp only [inner_zero_right, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
    one_mul, integral_complex_ofReal, integral_const_mul, Measure.integral_comp_mul_left,
    abs_of_pos (inv_pos.mpr Real.pi_pos), smul_eq_mul, f, abs_zero, Complex.ofReal_inj] at he
  rw [← he]
  field_simp

/-- Integrability, inversion at the wall, and quadratic decay of the cosine transform. -/
theorem inversion {W : ℝ → ℝ} (hw : ContDiff ℝ ∞ W) (hs : HasCompactSupport W) :
    Integrable (transform W) ∧ (∫ u, transform W u) = Real.pi / 2 * W 0 ∧
    ∃ C : ℝ, 0 < C ∧ ∀ u, |transform W u| ≤ C / (1 + u^2) := by
  have ht := integrable_of_bound hw.continuous (transform_bound hw hs)
  refine ⟨ht, integral_transform hw.continuous
    (hw.continuous.integrable_of_hasCompactSupport hs) ht, ?_⟩
  let A := (∫ t, |W t|) + (|deriv W 0| + ∫ t, |deriv (deriv W) t|) / 4
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨A + 1, by positivity, fun u => (transform_bound hw hs u).trans ?_⟩
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)

end Stacks.WallCos
