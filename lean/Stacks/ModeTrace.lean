-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.ModeAverage

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Metric Stacks.LocalCount
open scoped ENNReal
namespace Stacks.Patch.Spectrum

variable {d : ℕ} {D : Set (Euc d)} {k r : ℝ} {f : ℝ → ℝ}
  (S : Spectrum D k)

variable {ψ : Euc d → ℝ}

theorem mode_integral (j : ℕ) (hc : Continuous ψ) (hp : ∀ z, ψ z^2 ≤ 1) :
    Integrable (fun z => ψ z ^ 2 * S.φ j z^2) :=
  (S.basis.rep j).lp.integrable_sq.bdd_mul (hc.pow 2).aestronglyMeasurable
    (.of_forall fun x => by simp only [Real.norm_of_nonneg (sq_nonneg _)];exact hp x)

theorem atom_le (j : ℕ) (hc : Continuous ψ) (hp : ∀ z, ψ z^2 ≤ 1) : S.atom ψ j ≤ 1 := by
  have hi := (S.basis.rep j).lp.integrable_sq
  exact (integral_mono (S.mode_integral j hc hp) hi
    fun x => mul_le_of_le_one_left (sq_nonneg _) (hp x)).trans_eq
      ((S.basis.rep j).mass_eq.trans (S.basis.unit j))

theorem atom_summable (hc : Continuous ψ) (hp : ∀ z, ψ z^2 ≤ 1)
    (hf : tail_sum D r f) :
    Summable (fun j => |f (r * root D j)| * S.atom ψ j) := by
  unfold tail_sum at hf
  refine Summable.of_nonneg_of_le (fun j => mul_nonneg (abs_nonneg _) (S.atom_pos _ _))
    (fun j => ?_) hf
  exact mul_le_mul_of_nonneg_left ((S.atom_le _ hc hp).trans (one_le_pow₀
    (le_add_of_nonneg_right (Real.sqrt_nonneg _)))) (abs_nonneg _)

theorem pair_test (ψ : Euc d → ℝ) (j : ℕ) (r : ℝ) (he : Function.Even f) :
    (∫ s, f s ∂S.pair ψ r j) = f (r * root D j) * S.atom ψ j := by
  rw [pair,integral_smul_measure,
    ENNReal.toReal_ofReal (div_nonneg (S.atom_pos _ _) (by norm_num)),
    integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
    integral_dirac,integral_dirac,he _,smul_eq_mul,root]
  ring

theorem spectral_integrable (hc : Continuous ψ) (hp : ∀ z, ψ z^2 ≤ 1)
    (hf : tail_sum D r f) (he : Function.Even f) :
    Integrable f (S.frequencies ψ r) := by
  apply integrable_sum_measure
  · intro j
    exact ((integrable_dirac (by simp)).add_measure
      (integrable_dirac (by simp))).smul_measure ENNReal.ofReal_ne_top
  have h : Function.Even (fun x => ‖f x‖) := fun x => congrArg norm (he x)
  simp_rw [S.pair_test ψ _ r h,Real.norm_eq_abs]
  exact S.atom_summable hc hp hf

theorem weighted_test (hc : Continuous ψ) (hp : ∀ z, ψ z^2 ≤ 1)
    (hf : tail_sum D r f) (he : Function.Even f) :
    (∫ s, f s ∂S.frequencies ψ r) = ∫ x, ψ x^2 * S.diagonalTest r f x := by
  let F := fun j x => f (r * root D j) * (ψ x^2 * S.φ j x^2)
  have hi (j) : Integrable (F j) := (S.mode_integral j hc hp).const_mul _
  have hs : Summable (fun j => ∫ x, ‖F j x‖) := by
    have hh (j x) : ‖F j x‖ = |f (r * root D j)| * (ψ x^2 * S.φ j x^2) := by
      unfold F
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (mul_nonneg (sq_nonneg (ψ x)) (sq_nonneg (S.φ j x)))]
    simp_rw [hh,integral_const_mul]
    exact S.atom_summable hc hp hf
  have h := S.spectral_integrable hc hp hf he
  rw [frequencies] at h ⊢
  rw [integral_sum_measure h]
  simp_rw [S.pair_test ψ _ r he,atom,← integral_const_mul]
  rw [integral_tsum_of_summable_integral_norm hi hs]
  refine integral_congr_ae (.of_forall fun x => ?_)
  change (∑' j, F j x) = ψ x ^ 2 * S.diagonalTest r f x
  rw [diagonalTest,← tsum_mul_left]
  exact tsum_congr fun j => mul_left_comm _ _ _

end Stacks.Patch.Spectrum
