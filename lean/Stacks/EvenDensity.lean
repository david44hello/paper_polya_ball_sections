-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis

@[expose] public section

noncomputable section

namespace Stacks.Even

open MeasureTheory Set Filter Polynomial
open scoped Topology Real ContDiff

/-! ### Moments on a bounded interval -/

/-- The interval is open so no boundary values of the density are needed. -/
def moment (a b : ℝ) (f : ℝ → ℝ) (j : ℕ) : ℝ :=
  ∫ x in Ioo a b, x ^ j * f x

variable {a b : ℝ} {f : ℝ → ℝ}

theorem integrable_mul_on_interval (hf : IntegrableOn f (Ioo a b))
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc a b)) :
    IntegrableOn (fun x => g x * f x) (Ioo a b) :=
  hf.continuousOn_mul_of_subset hg isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self

theorem integrable_moment (hf : IntegrableOn f (Ioo a b)) (j : ℕ) :
    IntegrableOn (fun x => x ^ j * f x) (Ioo a b) :=
  integrable_mul_on_interval hf (continuousOn_id.pow j)

/-- Evaluating a polynomial against an integrable density uses only the indicated moments. -/
theorem integral_eval_mul (hf : IntegrableOn f (Ioo a b)) (p : ℝ[X]) :
    (∫ x in Ioo a b, p.eval x * f x) =
      ∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j * moment a b f j := by
  simp only [eval_eq_sum_range, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ (fun j _ => (integrable_moment hf j).const_mul (p.coeff j))]
  simp only [moment, integral_const_mul]

theorem integral_eval_mul_eq_zero (hf : IntegrableOn f (Ioo a b)) {n : ℕ}
    (hm : ∀ j ≤ n, moment a b f j = 0) {p : ℝ[X]} (hp : p.natDegree ≤ n) :
    (∫ x in Ioo a b, p.eval x * f x) = 0 := by
  rw [integral_eval_mul hf]
  exact Finset.sum_eq_zero fun j hj => mul_eq_zero_of_right _
    (hm j ((Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans hp))

/-- The Weierstrass argument in the dual pairing of continuous functions with an L¹
density. No continuity or pointwise boundary behaviour of the density is required. -/
theorem integral_continuous_mul_eq_zero (hf : IntegrableOn f (Ioo a b))
    (hm : ∀ j, moment a b f j = 0) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc a b)) :
    (∫ x in Ioo a b, g x * f x) = 0 := by
  let M := ∫ x in Ioo a b, ‖f x‖
  have hM : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
  have bound (ε : ℝ) (hε : 0 < ε) :
      ‖∫ x in Ioo a b, g x * f x‖ ≤ ε * M := by
    obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn a b g hg ε hε
    have hz : (∫ x in Ioo a b, p.eval x * f x) = 0 :=
      integral_eval_mul_eq_zero hf (fun j _ => hm j) (le_refl _)
    calc
      _ = ‖∫ x in Ioo a b, (g x * f x - p.eval x * f x)‖ := by
        rw [integral_sub (integrable_mul_on_interval hf hg)
          (integrable_mul_on_interval hf p.continuousOn), hz, sub_zero]
      _ ≤ ∫ x in Ioo a b, ε * ‖f x‖ := by
        apply norm_integral_le_of_norm_le (hf.norm.const_mul ε)
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        rw [← sub_mul, norm_mul, Real.norm_eq_abs, abs_sub_comm]
        exact mul_le_mul_of_nonneg_right (hp x (Ioo_subset_Icc_self hx)).le (norm_nonneg _)
      _ = ε * M := integral_const_mul _ _
  by_contra h
  have hpos := norm_pos_iff.mpr h
  have hden : 0 < M + 1 := by linarith
  have hle := bound _ (div_pos hpos hden)
  have heq := div_mul_cancel₀ ‖∫ x in Ioo a b, g x * f x‖ hden.ne'
  nlinarith [div_pos hpos hden]

/-- Vanishing of every ordinary moment determines an integrable function almost everywhere.
Use smooth compactly supported tests for the restricted volume measure. -/
theorem ae_eq_zero_of_moments (hf : IntegrableOn f (Ioo a b))
    (hm : ∀ j, moment a b f j = 0) :
    ∀ᵐ x ∂volume.restrict (Ioo a b), f x = 0 := by
  apply ae_eq_zero_of_integral_contDiff_smul_eq_zero (Integrable.locallyIntegrable hf)
  intro g hg _
  exact integral_continuous_mul_eq_zero hf hm hg.continuous.continuousOn

end Stacks.Even
end
