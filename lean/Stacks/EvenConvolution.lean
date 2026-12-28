-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.EvenAbel
public import Stacks.EvenStationary

@[expose] public section

noncomputable section

namespace Stacks.Even

open MeasureTheory Set Filter Polynomial
open scoped Topology Real ContDiff

/-! ### Testing the spectral kernel against the convolution -/

variable {R : ℝ} {φ f : ℝ → ℝ} {n : ℕ}

/-- Convolution with the variation, before the reflection in the stationary equation. -/
def convolve (f φ : ℝ → ℝ) : ℝ → ℝ := convolution f φ (ContinuousLinearMap.mul ℝ ℝ) volume

theorem convolve_apply (f φ : ℝ → ℝ) (u : ℝ) :
    convolve f φ u = ∫ r, f r * φ (u - r) := rfl

theorem convolve_reflect (f φ : ℝ → ℝ) (u : ℝ) :
    convolve f φ u = ∫ r, φ (u + r) * f (-r) := by
  rw [convolve_apply, ← integral_neg_eq_self (fun r => f r * φ (u - r)) volume]
  simp only [sub_neg_eq_add, mul_comm]

theorem Test.convolve_test (hφ : Test R φ) (hf : LocallyIntegrable f) (hs : Supported R f) :
    Test (2 * R + 1) (convolve f φ) := by
  refine ⟨hφ.compact.contDiff_convolution_right (n := ⊤) _ hf hφ.1, ?_⟩
  have hzero (u : ℝ) (hu : u ∉ Icc (-(2 * R)) (2 * R)) : convolve f φ u = 0 := by
    rw [convolve_apply]
    apply integral_eq_zero_of_ae
    filter_upwards [hs] with r hr
    by_cases hr' : r ∈ Icc (-R) R
    · have he : φ (u - r) = 0 := by
        by_contra h
        have ht := hφ.2 (subset_tsupport φ h)
        exact hu ⟨by linarith [ht.1, hr'.1], by linarith [ht.2, hr'.2]⟩
      simp [he]
    · simp [hr hr']
  have ht : tsupport (convolve f φ) ⊆ Icc (-(2 * R)) (2 * R) :=
    closure_minimal (fun u hu => by_contra fun he => hu (hzero u he)) isClosed_Icc
  exact ht.trans (Icc_subset_Ioo (by linarith) (by linarith))

theorem deriv_convolve (hφ : Test R φ) (hf : LocallyIntegrable f) :
    deriv (convolve f φ) = convolve f (deriv φ) :=
  funext fun x => (hφ.compact.hasDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
    hf (hφ.1.of_le (by simp)) x).deriv

theorem convolve_sub {ψ : ℝ → ℝ} (hφ : Test R φ) (hψ : Test R ψ)
    (hf : LocallyIntegrable f) :
    convolve f (φ - ψ) = convolve f φ - convolve f ψ := by
  ext x
  have hi : Integrable (fun t => f t * φ (x - t)) :=
    hφ.compact.convolutionExists_right (ContinuousLinearMap.mul ℝ ℝ) hf hφ.1.continuous x
  have hj : Integrable (fun t => f t * ψ (x - t)) :=
    hψ.compact.convolutionExists_right (ContinuousLinearMap.mul ℝ ℝ) hf hψ.1.continuous x
  simp only [Pi.sub_apply, convolve_apply, mul_sub, integral_sub hi hj]

theorem kernelOp_convolve (hφ : Test R φ) (hf : LocallyIntegrable f) (n : ℕ) :
    kernelOp n (convolve f φ) = convolve f (kernelOp n φ) := by
  induction n with
  | zero => exact deriv_convolve hφ hf
  | succ n ih =>
    have ht := hφ.kernelOp_test n
    rw [kernelOp, kernelOp, ih, deriv_convolve ht hf, deriv_convolve ht.deriv_test hf,
      convolve_sub ht.deriv_test.deriv_test ht hf]

/-- The variational stationarity input in the original two frequency integrals. -/
def SpectralStationary (R : ℝ) (n : ℕ) (f : ℝ → ℝ) : Prop :=
  ∀ φ, Test R φ → spectrum n (convolve f φ) = 0

theorem stationaryPairing_limit (hφ : Test R φ) (hf : LocallyIntegrable f)
    (hs : Supported R f) (n : ℕ) :
    Tendsto (stationaryPairing n f φ) (𝓝[>] 0)
      (𝓝 ((-1 : ℝ) ^ (n + 1) * spectrum n (convolve f φ))) := by
  have ht := kernel_identity (hφ.convolve_test hf hs) n
  unfold stationaryPairing
  simpa only [kernelOp_convolve hφ hf, convolve_reflect] using ht

theorem SpectralStationary.stationary (he : SpectralStationary R n f)
    (hf : LocallyIntegrable f) (hs : Supported R f) : Stationary R n f := by
  intro φ hφ
  simpa only [he φ hφ, mul_zero] using stationaryPairing_limit hφ hf hs n

theorem locallyIntegrable_conjugateInput (hf : Integrable f) :
    LocallyIntegrable (conjugateInput f) := by
  rw [locallyIntegrable_iff]
  intro K hK
  exact (hf.comp_neg.integrableOn).continuousOn_mul Real.continuous_exp.continuousOn hK

end Stacks.Even
end
