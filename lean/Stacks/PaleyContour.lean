-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PaleyLaplace
public import Stacks.PaleyRectangle

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped FourierTransform ComplexConjugate ContDiff
namespace Stacks.Paley

open Stationary

/-- On the appropriate half-plane the test absorbs the exponential type. -/
theorem profile_bound {R : ℝ} {φ : ℝ → ℝ} (hc : Continuous φ) (hs : HasCompactSupport φ)
    (z : ℂ) (ht : ∀ x ∈ tsupport φ, z.re * x ≤ -(R * |z.re|)) :
    ‖laplaceProfile φ z‖ ≤ Real.exp (-(R * |z.re|)) * ∫ x, ‖φ x‖ := by
  rw [laplaceProfile, ← integral_const_mul]
  refine norm_integral_le_of_norm_le
    ((hc.integrable_of_hasCompactSupport hs).norm.const_mul _) (ae_of_all _ fun x => ?_)
  by_cases hx : φ x = 0
  · simp [hx]
  rw [norm_mul, Complex.norm_real, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (ht x (subset_tsupport φ hx)))
    (norm_nonneg _)

/-- Three integrations by parts suffice for linear growth and a quadratic
bound on the product. -/
theorem profile_decay {R : ℝ} {φ : ℝ → ℝ} (hc : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ)
    (z : ℂ) (ht : ∀ x ∈ tsupport φ, z.re * x ≤ -(R * |z.re|)) :
    ‖laplaceProfile φ z‖ * ‖z‖ ^ 3 ≤
      Real.exp (-(R * |z.re|)) * ∫ x, ‖deriv (deriv (deriv φ)) x‖ := by
  have h₁ := (contDiff_infty_iff_deriv.mp hc).2
  have h₂ := (contDiff_infty_iff_deriv.mp h₁).2
  have h₃ := (contDiff_infty_iff_deriv.mp h₂).2
  have he := profile_bound (R := R) h₃.continuous hs.deriv.deriv.deriv z
    (fun x hx => ht x (tsupport_deriv_subset (tsupport_deriv_subset (tsupport_deriv_subset hx))))
  rw [profile_deriv h₂ hs.deriv.deriv, profile_deriv h₁ hs.deriv, profile_deriv hc hs,
    norm_neg, norm_mul, norm_neg, norm_mul, norm_neg, norm_mul] at he
  exact le_trans (le_of_eq (by ring)) he

theorem product_decay {P : ℂ → ℂ} {R C : ℝ} (hC : 0 < C)
    (hg : ∀ z, ‖P z‖ ≤ C * (1 + ‖z‖) * Real.exp (R * |z.re|))
    {φ : ℝ → ℝ} (hc : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ)
    (z : ℂ) (hz : 1 ≤ ‖z‖) (ht : ∀ x ∈ tsupport φ, z.re * x ≤ -(R * |z.re|)) :
    ‖laplaceProfile φ z * P (-z)‖ * ‖z‖ ^ 2 ≤
      2 * C * ∫ x, ‖deriv (deriv (deriv φ)) x‖ := by
  have h := hg (-z)
  rw [norm_neg, Complex.neg_re, abs_neg] at h
  let A := ∫ x, ‖deriv (deriv (deriv φ)) x‖
  rw [norm_mul]
  calc
    _ ≤ ‖laplaceProfile φ z‖ * (C * (2 * ‖z‖) * Real.exp (R * |z.re|)) * ‖z‖ ^ 2 := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h.trans ?_)
        (norm_nonneg _)) (sq_nonneg _)
      gcongr
      linarith
    _ = (‖laplaceProfile φ z‖ * ‖z‖ ^ 3) * (2 * C * Real.exp (R * |z.re|)) := by ring
    _ ≤ (Real.exp (-(R * |z.re|)) * A) * (2 * C * Real.exp (R * |z.re|)) :=
      mul_le_mul_of_nonneg_right (profile_decay hc hs z ht) (by positivity)
    _ = 2 * C * A := by rw [Real.exp_neg]; field_simp

/-- The sign of a chooses the half-plane. For a test beyond the corresponding
endpoint, its Laplace transform cancels the type of P throughout the contour. -/
theorem test_integral_zero {P : ℂ → ℂ} {R : ℝ} (ha : Differentiable ℂ P)
    (hg : ∃ C : ℝ, 0 < C ∧ ∀ z, ‖P z‖ ≤ C * (1 + ‖z‖) * Real.exp (R * |z.re|))
    {φ : ℝ → ℝ} (hc : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ)
    {a : ℝ} (h₁ : 1 ≤ |a|) (ht : ∀ x ∈ tsupport φ, R * |a| ≤ a * x) :
    (∫ k : ℝ, laplaceProfile φ (a * (k : ℂ) * Complex.I) *
      P (-(a * (k : ℂ) * Complex.I))) = 0 := by
  obtain ⟨C, hC, h⟩ := hg
  let L (w : ℂ) := a * w * Complex.I
  have hl : Differentiable ℂ L := by unfold L; fun_prop
  have hp := entire hs (hc.continuous.integrable_of_hasCompactSupport hs)
  refine close_upper (F := fun w => laplaceProfile φ (L w) * P (-(L w)))
    ((hp.comp hl).mul (ha.comp hl.neg))
    (C := 2 * C * ∫ x, ‖deriv (deriv (deriv φ)) x‖) ?_
  intro w hw hnorm
  have hle : ‖w‖ ≤ ‖L w‖ := by
    simp only [L, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
    exact le_mul_of_one_le_left (norm_nonneg _) h₁
  refine (mul_le_mul_of_nonneg_left (by gcongr : ‖w‖ ^ 2 ≤ ‖L w‖ ^ 2)
    (norm_nonneg _)).trans (product_decay hC h hc hs (L w) (hnorm.trans hle) ?_)
  intro x hx
  have he : (L w).re = -(a * w.im) := by simp [L]
  rw [he, abs_neg, abs_mul, abs_of_nonneg hw]
  linarith only [mul_le_mul_of_nonneg_right (ht x hx) hw]

theorem test_pair_zero {P : ℂ → ℂ} {R : ℝ} (ha : Differentiable ℂ P)
    (hg : ∃ C : ℝ, 0 < C ∧ ∀ z, ‖P z‖ ≤ C * (1 + ‖z‖) * Real.exp (R * |z.re|))
    {φ : ℝ → ℝ} (hc : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ)
    (ht : tsupport φ ⊆ Ioi R ∨ tsupport φ ⊆ Iio (-R)) :
    (∫ k : ℝ, 𝓕⁻ (fun x => (φ x : ℂ)) k * boundary P k) = 0 := by
  have hπ : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have line (k : ℝ) : 𝓕⁻ (fun x => (φ x : ℂ)) k * boundary P k =
      laplaceProfile φ (↑(2 * Real.pi) * (k : ℂ) * Complex.I) *
        P (-(↑(2 * Real.pi) * (k : ℂ) * Complex.I)) := by
    rw [Real.fourierInv_eq_fourier_neg, ← boundary_profile]
    simp [boundary]
  simp_rw [line]
  rcases ht with ht | ht
  · refine test_integral_zero ha hg hc hs (hπ.trans (le_abs_self _)) ?_
    intro x hx
    rw [abs_of_pos Real.two_pi_pos, mul_comm R]
    exact mul_le_mul_of_nonneg_left (ht hx).le Real.two_pi_pos.le
  · rw [← integral_neg_eq_self (fun k : ℝ => laplaceProfile φ
      (↑(2 * Real.pi) * (k : ℂ) * Complex.I) * P (-(↑(2 * Real.pi) * (k : ℂ) * Complex.I)))
      volume]
    have hm : 1 ≤ |-(2 * Real.pi)| := by rw [abs_neg, abs_of_pos Real.two_pi_pos]; exact hπ
    have e := test_integral_zero ha hg hc hs hm (by
      intro x hx
      rw [abs_neg, abs_of_pos Real.two_pi_pos, mul_comm R, neg_mul, ← mul_neg]
      have h : x < -R := ht hx
      exact mul_le_mul_of_nonneg_left (by linarith : R ≤ -x) Real.two_pi_pos.le)
    simpa only [Complex.ofReal_neg, neg_mul, mul_neg] using e

end Stacks.Paley
