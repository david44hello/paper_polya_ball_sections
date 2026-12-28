-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Drum.Analysis

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Complex
namespace Stacks.Paley

/-- Close the real line in the upper half-plane. On the three outer edges of
the growing rectangle the quadratic decay beats the linear edge length. -/
theorem close_upper {F : ℂ → ℂ} (ha : Differentiable ℂ F) {C : ℝ}
    (hb : ∀ z : ℂ, 0 ≤ z.im → 1 ≤ ‖z‖ → ‖F z‖ * ‖z‖ ^ 2 ≤ C) :
    (∫ x : ℝ, F x) = 0 := by
  by_cases hi : Integrable (fun x : ℝ => F x)
  · refine tendsto_nhds_unique
      (intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot tendsto_id) ?_
    let U (T : ℝ) := ∫ x : ℝ in -T..T, F (x + T * I)
    let V (T a : ℝ) := ∫ y : ℝ in (0 : ℝ)..T, F (a + y * I)
    have rect (T : ℝ) : (∫ x : ℝ in -T..T, F x) - U T + I * V T T - I * V T (-T) = 0 := by
      have e := integral_boundary_rect_eq_zero_of_differentiableOn F (-(T : ℂ))
        (T + T * I) ha.differentiableOn
      simpa [U, V, smul_eq_mul] using e
    have bound {T : ℝ} (hT : 1 ≤ T) (z : ℂ) (hz : 0 ≤ z.im) (ht : T ≤ ‖z‖) :
        ‖F z‖ ≤ C / T ^ 2 := by
      have : 0 < T := by linarith
      rw [le_div_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_left (by gcongr : T ^ 2 ≤ ‖z‖ ^ 2)
        (norm_nonneg _)).trans (hb z hz (hT.trans ht))
    have side {T : ℝ} (hT : 1 ≤ T) (a : ℝ) (he : |a| = T) :
        ‖V T a‖ ≤ C / T := by
      have ht : 0 < T := by linarith
      have h : ∀ y ∈ Set.uIoc (0 : ℝ) T, ‖F (a + y * I)‖ ≤ C / T ^ 2 := by
        intro y hy
        rw [Set.uIoc_of_le ht.le] at hy
        refine bound hT _ (by simpa using hy.1.le) ?_
        simpa [he] using abs_re_le_norm ((a : ℂ) + y * I)
      refine (intervalIntegral.norm_integral_le_of_norm_le_const h).trans ?_
      rw [sub_zero, abs_of_pos ht]
      exact le_of_eq (by field_simp)
    have top {T : ℝ} (hT : 1 ≤ T) : ‖U T‖ ≤ 2 * C / T := by
      have ht : 0 < T := by linarith
      have h : ∀ x ∈ Set.uIoc (-T) T, ‖F (x + T * I)‖ ≤ C / T ^ 2 := by
        intro x _
        refine bound hT _ (by simpa using ht.le) ?_
        simpa [abs_of_pos ht] using abs_im_le_norm ((x : ℂ) + T * I)
      refine (intervalIntegral.norm_integral_le_of_norm_le_const h).trans ?_
      rw [abs_of_pos (by linarith : 0 < T - -T)]
      exact le_of_eq (by field_simp; ring)
    refine squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop tendsto_id :
      Tendsto (fun T : ℝ => (4 * C) / T) atTop (𝓝 0))
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    have ht : 0 < T := by linarith
    have e : (∫ x : ℝ in -T..T, F x) = U T - I * V T T + I * V T (-T) := by
      linear_combination rect T
    change ‖∫ x : ℝ in -T..T, F x‖ ≤ 4 * C / T
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl) |>.trans ?_)
    rw [norm_mul, norm_mul, norm_I, one_mul, one_mul]
    have h₁ := side hT T (abs_of_pos ht)
    have h₂ := side hT (-T) (by rw [abs_neg, abs_of_pos ht])
    exact (add_le_add (add_le_add (top hT) h₁) h₂).trans (le_of_eq (by ring))
  · exact integral_undef hi

end Stacks.Paley
