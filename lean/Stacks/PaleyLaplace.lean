-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.StationaryRepresentation

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped FourierTransform ComplexConjugate ContDiff
namespace Stacks.Paley

open Stationary

def boundary (P : ℂ → ℂ) (k : ℝ) := P ((-2 * Real.pi * k : ℝ) * Complex.I)

/-- An integrable compactly supported profile has an entire Laplace transform. -/
theorem entire {f : ℝ → ℝ} (hs : HasCompactSupport f) (hi : Integrable f) :
    Differentiable ℂ (laplaceProfile f) := by
  intro z₀
  let F (z : ℂ) (x : ℝ) := Complex.exp (z * x) * (f x : ℂ)
  let D (z : ℂ) (x : ℝ) := Complex.exp (z * x) * x * (f x : ℂ)
  have hf (z) : AEStronglyMeasurable (F z) volume :=
    (show Continuous (fun x : ℝ => Complex.exp (z * x)) by fun_prop).aestronglyMeasurable.mul
      hi.ofReal.aestronglyMeasurable
  have hd : AEStronglyMeasurable (D z₀) volume :=
    (show Continuous (fun x : ℝ => Complex.exp (z₀ * x) * x) by fun_prop).aestronglyMeasurable.mul
      hi.ofReal.aestronglyMeasurable
  have h0 : Integrable (F z₀) := by
    obtain ⟨C, hC⟩ := hs.exists_bound_of_continuousOn
      (show Continuous (fun x : ℝ => Complex.exp (z₀ * x)) by fun_prop).continuousOn
    refine (hi.norm.const_mul C).mono' (hf z₀) (ae_of_all _ fun x => ?_)
    by_cases hx : f x = 0
    · simp [F, hx]
    unfold F
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right (hC x (subset_tsupport f hx)) (norm_nonneg _)
  have hc : Continuous (fun q : ℂ × ℝ => Complex.exp (q.1 * q.2) * q.2) := by fun_prop
  obtain ⟨C, hC⟩ := ((isCompact_closedBall z₀ 1).prod hs).exists_bound_of_continuousOn
    hc.continuousOn
  have hb : ∀ᵐ x ∂volume, ∀ z ∈ Metric.closedBall z₀ 1, ‖D z x‖ ≤ C * ‖f x‖ := by
    refine ae_of_all _ fun x z hz => ?_
    by_cases hx : f x = 0
    · simp [D, hx]
    unfold D
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right (hC (z, x) ⟨hz, subset_tsupport f hx⟩) (norm_nonneg _)
  have hder (x : ℝ) (z : ℂ) : HasDerivAt (fun w => F w x) (D z x) z := by
    simpa only [one_mul] using (((hasDerivAt_id' z).mul_const (x : ℂ)).cexp.mul_const (f x : ℂ))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D)
    (Metric.closedBall_mem_nhds z₀ zero_lt_one) (Eventually.of_forall hf) h0 hd hb
    (hi.norm.const_mul C) (ae_of_all _ fun x z _ => hder x z)).2.differentiableAt

theorem boundary_profile (f : ℝ → ℝ) :
    boundary (laplaceProfile f) = 𝓕 (fun x => (f x : ℂ)) := by
  ext1 k
  rw [boundary, laplaceProfile, Real.fourier_eq']
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [RCLike.inner_apply, conj_trivial, Complex.ofReal_mul, smul_eq_mul]
  ring_nf

/-- Move a derivative from a compact test to the exponential. -/
theorem profile_deriv {φ : ℝ → ℝ} (hc : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) (z : ℂ) :
    laplaceProfile (deriv φ) z = -(z * laplaceProfile φ z) := by
  let u (x : ℝ) := Complex.exp (z * x)
  let v (x : ℝ) := (φ x : ℂ)
  have h := contDiff_infty_iff_deriv.mp hc
  have hu : Continuous u := by unfold u; fun_prop
  have hv : Continuous v := Complex.continuous_ofReal.comp hc.continuous
  have hk : HasCompactSupport v := hs.comp_left (g := Complex.ofReal) (by simp)
  have du (x : ℝ) : HasDerivAt u (z * u x) x := by
    simpa [u, mul_comm] using ((hasDerivAt_id' x).ofReal_comp.const_mul z).cexp
  have dv (x : ℝ) : HasDerivAt v (Complex.ofReal (deriv φ x)) x :=
    (h.1 x).hasDerivAt.ofReal_comp
  have e := integral_mul_deriv_eq_deriv_mul_of_integrable (u := u) (v := v)
    (u' := fun x => z * u x) (v' := fun x => Complex.ofReal (deriv φ x))
    (fun x _ => du x) (fun x _ => dv x)
    ((hu.mul (Complex.continuous_ofReal.comp h.2.continuous)).integrable_of_hasCompactSupport
      ((hs.deriv.comp_left (g := Complex.ofReal) (by simp)).mul_left))
    (((continuous_const.mul hu).mul hv).integrable_of_hasCompactSupport hk.mul_left)
    ((hu.mul hv).integrable_of_hasCompactSupport hk.mul_left)
  simp only [mul_assoc, integral_const_mul] at e
  exact e

end Stacks.Paley
