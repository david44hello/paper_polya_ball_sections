-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PatchTrace
public import Stacks.Counting

@[expose] public noncomputable section
open Drum MeasureTheory Set Filter Topology
open scoped FourierTransform ENNReal ContDiff

namespace Stacks.LocalCount
variable {d : ℕ} {U : Set (Euc d)} {k r : ℝ}

def oneNorm (u : Euc d → ℝ) := ∫ x, |u x|

theorem oneNorm_nonneg (u : Euc d → ℝ) : 0 ≤ oneNorm u :=
  integral_nonneg fun _ => abs_nonneg _

/-- A Fourier split at an arbitrary frequency. The angular frequency is
larger by a factor 2π, which is not needed in this estimate. -/
theorem nash {u : Euc d → ℝ} (hu : u ∈ testFunctions U) (hr : 0 < r) :
    mass u ≤ unitBallVol d * r^d * (oneNorm u)^2 + energy u / r^2 := by
  let w := fun ξ => ‖𝓕 (toC u) ξ‖^2
  let S := Metric.ball (0 : Euc d) r
  have hi : Integrable w := (mass_eq_fourier hu).1
  have he : Integrable (fun ξ => kin ξ * w ξ) := (energy_eq_fourier hu).1
  have hS : MeasurableSet S := Metric.isOpen_ball.measurableSet
  have h₁ : (∫ ξ in S, w ξ) ≤ unitBallVol d * r^d * (oneNorm u)^2 := by
    have h : ∀ ξ, ‖𝓕 (toC u) ξ‖ ≤ oneNorm u := by
      intro ξ
      refine (Real.norm_fourier_le_integral_norm (toC u) ξ).trans_eq ?_
      simp [toC,oneNorm,Real.norm_eq_abs]
    have hle : (∫ ξ in S, w ξ) ≤ ∫ _ in S, (oneNorm u)^2 :=
      integral_mono hi.integrableOn (integrableOn_const Metric.isBounded_ball.measure_lt_top.ne)
        (fun ξ => pow_le_pow_left₀ (norm_nonneg _) (h ξ) _)
    refine hle.trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, measureReal_def,
      Measure.addHaar_ball_of_pos volume _ hr,finrank_euclideanSpace_fin,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_pos hr _).le]
    unfold unitBallVol
    ring
  have h₂ : (∫ ξ in Sᶜ, w ξ) ≤ energy u / r^2 := by
    rw [le_div_iff₀' (sq_pos_of_pos hr),← integral_const_mul,(energy_eq_fourier hu).2]
    refine le_trans (setIntegral_mono_on (hi.integrableOn.const_mul _)
      he.integrableOn hS.compl ?_) (setIntegral_le_integral he
        (.of_forall fun ξ => mul_nonneg (sq_nonneg _) (sq_nonneg _)))
    intro ξ hξ
    have h : r ≤ ‖ξ‖ := by simpa [S,Metric.mem_ball] using hξ
    have hle := h.trans (le_mul_of_one_le_left (norm_nonneg ξ)
      (show 1 ≤ 2 * Real.pi by linarith [Real.pi_gt_three]))
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le hle 2) (sq_nonneg _)
  exact (mass_eq_fourier hu).2.le.trans ((integral_add_compl hS hi).symm.le.trans (add_le_add h₁ h₂))

def low (S : Patch.Spectrum U k) (f : Euc d → ℝ) :=
  ∑ j ∈ S.active, l2Inner (S.φ j) f ^ 2

theorem low_le_mass (S : Patch.Spectrum U k) {f : Euc d → ℝ} (hf : f ∈ testFunctions U) :
    low S f ≤ mass f := by
  have h := (S.basis.series S.dim S.domain (UpperTrial.Represents.core
    (⟨f,hf⟩ : testFunctions U))).1
  exact (h.summable.sum_le_tsum S.active (fun i _ => sq_nonneg _)).trans_eq h.tsum_eq

end Stacks.LocalCount
