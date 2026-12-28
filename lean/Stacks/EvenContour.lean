-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.EvenStationary

@[expose] public section

noncomputable section

namespace Stacks.Even

open MeasureTheory Set Filter Polynomial
open scoped Topology Real ContDiff

/-! ### A local fourth-power estimate by Cauchy's rectangle theorem

To use stationarity it suffices to bound the regularisations uniformly on the
interval. Integration over a fixed rectangle with moving bottom edge reduces
this to a positive Poisson kernel estimate. -/

variable {R ε : ℝ} {b : ℝ → ℝ}

def cauchy (R : ℝ) (b : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ s in Ioo (-R) R, (b s : ℂ) / (z - s)

theorem cauchy_ne {z : ℂ} (hz : 0 < z.im) (s : ℝ) : z - s ≠ 0 := by
  simpa using denominator_ne hz 1 s

theorem cauchy_integrable (hb : IntegrableOn b (Ioo (-R) R)) {z : ℂ} (hz : 0 < z.im) :
    IntegrableOn (fun s : ℝ => (b s : ℂ) / (z - s)) (Ioo (-R) R) := by
  have h : IntegrableOn (fun s => (b s : ℂ)) (Ioo (-R) R) := hb.ofReal
  have hc : Continuous (fun s : ℝ => (z - s)⁻¹) :=
    Continuous.inv₀ (by fun_prop) (cauchy_ne hz)
  simp only [div_eq_mul_inv]
  exact h.mul_continuousOn_of_subset hc.continuousOn measurableSet_Ioo isCompact_Icc
    Ioo_subset_Icc_self

theorem cauchy_differentiable (hb : IntegrableOn b (Ioo (-R) R)) {z : ℂ} (hz : 0 < z.im) :
    DifferentiableAt ℂ (cauchy R b) z := by
  let F (w : ℂ) (s : ℝ) := (b s : ℂ) / (w - s)
  let G (w : ℂ) (s : ℝ) := -(b s : ℂ) / (w - s) ^ 2
  have hp : 0 < z.im / 2 := by positivity
  have hu : {w : ℂ | z.im / 2 < w.im} ∈ 𝓝 z :=
    (isOpen_lt continuous_const Complex.continuous_im).mem_nhds (by change _ < _; linarith)
  have hmeas : AEStronglyMeasurable (G z) (volume.restrict (Ioo (-R) R)) := by
    have hc : Continuous (fun s : ℝ => ((z - s) ^ 2)⁻¹) :=
      Continuous.inv₀ (by fun_prop) fun s => pow_ne_zero _ (cauchy_ne hz s)
    unfold G
    simp only [div_eq_mul_inv]
    exact hb.ofReal.aestronglyMeasurable.neg.mul hc.aestronglyMeasurable
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
    (bound := fun s => ‖b s‖ / (z.im / 2) ^ 2) hu
    (Eventually.mono hu fun w hw => (cauchy_integrable hb (hp.trans hw)).aestronglyMeasurable)
    (cauchy_integrable hb hz) hmeas
  refine (hd ?_ (hb.norm.div_const _) ?_).2.differentiableAt
  · refine .of_forall fun s w hw => ?_
    have hle : z.im / 2 ≤ ‖w - s‖ := by
      have hw' : z.im / 2 < w.im := hw
      exact hw'.le.trans (by simpa using Complex.im_le_norm (w - s))
    dsimp only [G]
    rw [norm_div, norm_neg, Complex.norm_real, norm_pow]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
      (pow_le_pow_left₀ hp.le hle _)
  · refine .of_forall fun s w hw => ?_
    have hw' : 0 < w.im := hp.trans hw
    simpa [F, G] using (hasDerivAt_const w (b s : ℂ)).fun_div
      ((hasDerivAt_id' w).sub_const (s : ℂ)) (cauchy_ne hw' s)

theorem cauchy_continuous (hb : IntegrableOn b (Ioo (-R) R)) (hε : 0 < ε) :
    Continuous (fun x => cauchy R b (point x ε)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have hc : ContinuousAt (fun x => point x ε) x := by unfold point; fun_prop
  exact ContinuousAt.comp (f := fun x => point x ε)
    (cauchy_differentiable hb (z := point x ε) (by simpa using hε)).continuousAt hc

theorem cauchy_far_bound (hb : IntegrableOn b (Ioo (-R) R)) (x y : ℝ)
    (h : y = 1 ∨ x = -(R + 1) ∨ x = R + 1) :
    ‖cauchy R b (point x y) ^ 4‖ ≤ (∫ s in Ioo (-R) R, ‖b s‖) ^ 4 := by
  rw [norm_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  apply norm_integral_le_of_norm_le hb.norm
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  rw [norm_div, Complex.norm_real]
  apply div_le_self (norm_nonneg _)
  rcases h with rfl | rfl | rfl
  · simpa using Complex.im_le_norm (point x 1 - s)
  · have he := Complex.re_le_norm ((s : ℂ) - point (-(R + 1)) y)
    rw [Complex.sub_re, point_re, Complex.ofReal_re, norm_sub_rev] at he
    linarith [hs.1]
  · have he := Complex.re_le_norm (point (R + 1) y - s)
    rw [Complex.sub_re, point_re, Complex.ofReal_re] at he
    linarith [hs.2]

/-- A uniform bound for the complex fourth *power*, without absolute values inside.
The other three sides are separated by at least one from the support. -/
theorem contour_bound (hR : 0 < R) (hb : IntegrableOn b (Ioo (-R) R))
    (hε : 0 < ε) (hle : ε ≤ 1) :
    ‖∫ x in Ioc (-(R + 1)) (R + 1), cauchy R b (point x ε) ^ 4‖ ≤
      (∫ s in Ioo (-R) R, ‖b s‖) ^ 4 * (2 * (R + 1) + 2) := by
  let a := R + 1
  let M := (∫ s in Ioo (-R) R, ‖b s‖) ^ 4
  let F (z : ℂ) := cauchy R b z ^ 4
  have ha : 0 < a := by unfold a; linarith
  have hd : DifferentiableOn ℂ F
      (Set.uIcc (point (-a) ε).re (point a 1).re ×ℂ
        Set.uIcc (point (-a) ε).im (point a 1).im) := by
    intro z hz
    have hy : z.im ∈ Set.uIcc ε 1 := by simpa using hz.2
    rw [uIcc_of_le hle] at hy
    exact ((cauchy_differentiable hb (hε.trans_le hy.1)).pow 4).differentiableWithinAt
  have he := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F _ _ hd
  simp only [point_re, point_im, smul_eq_mul] at he
  let H (y : ℝ) := ∫ x in -a..a, F (point x y)
  let V (x : ℝ) := ∫ y in ε..1, F (point x y)
  change H ε - H 1 + Complex.I * V a - Complex.I * V (-a) = 0 at he
  have ht : ‖H 1‖ ≤ M * (2 * a) := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (fun x _ => cauchy_far_bound hb x 1 (.inl rfl))).trans ?_
    rw [abs_of_pos (by linarith)]
    exact le_of_eq (by unfold M; ring)
  have hv (x : ℝ) (hx : x = -a ∨ x = a) : ‖Complex.I * V x‖ ≤ M := by
    rw [norm_mul, Complex.norm_I, one_mul]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (fun y _ => cauchy_far_bound hb x y (.inr hx))).trans ?_
    exact mul_le_of_le_one_right (by positivity) (abs_le.mpr ⟨by linarith, by linarith⟩)
  rw [← intervalIntegral.integral_of_le (show -(R + 1) ≤ R + 1 by linarith)]
  change ‖H ε‖ ≤ M * (2 * a + 2)
  rw [show H ε = H 1 - Complex.I * V a + Complex.I * V (-a) by linear_combination he]
  refine (norm_add_le _ _).trans ?_
  linarith [norm_sub_le (H 1) (Complex.I * V a), hv a (.inr rfl), hv (-a) (.inl rfl)]

end Stacks.Even
end
