-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.EvenSpectrum
public import Stacks.EvenRegularization

@[expose] public section

noncomputable section

namespace Stacks.Even

open MeasureTheory Set Filter Polynomial
open scoped Topology Real ContDiff

/-! ### Abel limit on smooth tests -/

variable {R ε : ℝ} {φ : ℝ → ℝ}

theorem abel_sine (hε : 0 < ε) (u : ℝ) :
    (∫ k in Ioi (0 : ℝ), Real.exp (-ε * k) * sine k u) = oddKernel ε u := by
  let a := point (-ε) u
  have ha : a.re < 0 := by simpa [a] using hε
  have hi := integrableOn_exp_mul_complex_Ioi ha 0
  have he : (∫ k in Ioi (0 : ℝ), (Complex.exp (a * k)).im) =
      (∫ k : ℝ in Ioi 0, Complex.exp (a * k)).im := integral_im hi
  rw [integral_exp_mul_complex_Ioi ha] at he
  simp only [Complex.exp_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, a, point_im, point_re, mul_zero, sub_zero, zero_add,
    Complex.ofReal_zero, Complex.exp_zero, Complex.div_im, Complex.normSq_apply,
    Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im, neg_zero, zero_mul,
    zero_div] at he
  simpa [sine, oddKernel, mul_comm, add_comm, sq, neg_div] using he

theorem abel_integral (hφ : Test R φ) (hε : 0 < ε) :
    (∫ u, φ u * oddKernel ε u) =
      ∫ k in Ioi (0 : ℝ), Real.exp (-ε * k) * action (sine k) φ := by
  let F (u k : ℝ) := (φ u * Real.exp (-ε * k)) * sine k u
  have hi : Integrable (Function.uncurry F) (volume.prod (volume.restrict (Ioi 0))) := by
    have hc : Continuous (fun p : ℝ × ℝ => sine p.2 p.1) := by unfold sine; fun_prop
    apply ((hφ.1.continuous.integrable_of_hasCompactSupport hφ.compact).mul_prod
      (integrableOn_exp_mul_Ioi (neg_neg_of_pos hε) 0)).mul_bdd hc.aestronglyMeasurable (c := 1)
    exact .of_forall fun p => (Real.norm_eq_abs _).trans_le (Real.abs_sin_le_one _)
  calc
    _ = ∫ u, ∫ k in Ioi (0 : ℝ), F u k := by
      simp only [F, mul_assoc, integral_const_mul, abel_sine hε]
    _ = _ := by
      rw [integral_integral_swap hi]
      apply integral_congr_ae
      refine .of_forall fun k => ?_
      dsimp only [action]
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact .of_forall fun u => by dsimp only [F]; ring

/-- Abel regularisation converges on tests to the undamped sine-transform pairing. -/
theorem abel_tendsto (hφ : Test R φ) :
    Tendsto (fun ε => ∫ u, φ u * oddKernel ε u) (𝓝[>] 0)
      (𝓝 (∫ k in Ioi (0 : ℝ), action (sine k) φ)) := by
  have hi := (sine_action_integrable hφ).integrableOn (s := Ioi 0)
  have ht : Tendsto (fun ε => ∫ k in Ioi (0 : ℝ), Real.exp (-ε * k) * action (sine k) φ)
      (𝓝[>] 0) (𝓝 (∫ k in Ioi (0 : ℝ), action (sine k) φ)) := by
    apply tendsto_integral_filter_of_dominated_convergence _ _ _ hi.norm
    · refine .of_forall fun k => ?_
      have hc : Continuous (fun e => Real.exp (-e * k) * action (sine k) φ) := by fun_prop
      simpa using (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
    · exact .of_forall fun e => (Continuous.aestronglyMeasurable
        (show Continuous (fun k => Real.exp (-e * k)) by fun_prop)).mul hi.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with e he
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
      rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (le_of_lt he)) (le_of_lt hk)))
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with e he
  exact (abel_integral hφ he).symm

/-- Smooth correction to the principal value kernel. -/
def low (u : ℝ) := ∫ t in Ioc (0 : ℝ) 1, decay t u

theorem low_mul (u : ℝ) : u * low u = 1 - Real.exp (-u) := by
  have ht := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) Real.exp (-u)
  rw [smul_eq_mul, intervalIntegral.integral_of_le zero_le_one, integral_exp,
    mul_one, mul_zero, Real.exp_zero] at ht
  unfold low decay
  simp only [neg_mul, mul_comm u] at ht ⊢
  linarith

theorem low_prod_integrable (hφ : Test R φ) :
    Integrable (fun p : ℝ × ℝ => φ p.1 * decay p.2 p.1)
      (volume.prod (volume.restrict (Ioc 0 1))) := by
  have hc : Continuous (fun p : ℝ × ℝ => φ p.1 * decay p.2 p.1) :=
    (hφ.1.continuous.comp continuous_fst).mul (by unfold decay; fun_prop)
  have hi := hφ.1.continuous.integrable_of_hasCompactSupport (μ := volume) hφ.compact
  have hj : IntegrableOn (fun _ : ℝ => Real.exp R) (Ioc 0 1) :=
    integrableOn_const (by simp)
  apply (hi.norm.mul_prod hj).mono' hc.aestronglyMeasurable
  have he : ∀ᵐ p : ℝ × ℝ ∂volume.prod (volume.restrict (Ioc 0 1)), p.2 ∈ Ioc (0 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [he] with p hp
  rw [norm_mul, decay, Real.norm_eq_abs (Real.exp _), abs_of_pos (Real.exp_pos _)]
  by_cases hx : φ p.1 = 0
  · simp [hx]
  have h := hφ.2 (subset_tsupport φ hx)
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply Real.exp_le_exp.mpr
  have hR : 0 < R := by linarith [h.1, h.2]
  nlinarith [mul_nonneg hp.1.le (show 0 ≤ R + p.1 by linarith [h.1]),
    mul_le_mul_of_nonneg_left hp.2 hR.le]

theorem low_integrable (hφ : Test R φ) : Integrable (fun u => φ u * low u) := by
  simpa only [low, integral_const_mul] using (low_prod_integrable hφ).integral_prod_left

theorem low_integral (hφ : Test R φ) :
    (∫ u, φ u * low u) = ∫ t in Ioc (0 : ℝ) 1, action (decay t) φ := by
  have he := integral_integral_swap (f := fun u t => φ u * decay t u) (low_prod_integrable hφ)
  simpa only [low, integral_const_mul, action] using he

/-- The difference between the two Abel kernels has a removable singularity in
the limit. Domination by the low-frequency integral rules out a term at zero. -/
theorem correction_tendsto (hφ : Test R φ) :
    Tendsto (fun ε => ∫ u, φ u * low u * (u ^ 2 / (u ^ 2 + ε ^ 2))) (𝓝[>] 0)
      (𝓝 (∫ u, φ u * low u)) := by
  have hi := low_integrable hφ
  apply tendsto_integral_filter_of_dominated_convergence _ _ _ hi.norm
  · filter_upwards [Measure.ae_ne (volume : Measure ℝ) 0] with u hu
    have hc : ContinuousAt (fun e => φ u * low u * (u ^ 2 / (u ^ 2 + e ^ 2))) 0 :=
      continuousAt_const.mul (continuousAt_const.div (by fun_prop) (by simp [hu]))
    simpa [div_self (pow_ne_zero 2 hu)] using
      hc.continuousWithinAt (s := Ioi 0) |>.tendsto
  · refine .of_forall fun e => hi.aestronglyMeasurable.mul ?_
    exact (show Measurable (fun u : ℝ => u ^ 2 / (u ^ 2 + e ^ 2)) by fun_prop).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with e he
    have hp : 0 < e := he
    refine .of_forall fun u => ?_
    rw [norm_mul, Real.norm_eq_abs (_ / _), abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (norm_nonneg _) (div_le_one_of_le₀ (by nlinarith) (by positivity))

theorem abel_split (hφ : Test R φ) (hε : 0 < ε) :
    (∫ u, oddKernel ε u * (Real.exp (-u) * φ u)) =
      (∫ u, φ u * oddKernel ε u) - ∫ u, φ u * low u * (u ^ 2 / (u ^ 2 + ε ^ 2)) := by
  have hi : Integrable (fun u => φ u * oddKernel ε u) := by
    apply (hφ.1.continuous.integrable_of_hasCompactSupport hφ.compact).mul_bdd
      _ (.of_forall (oddKernel_bound hε))
    unfold oddKernel
    exact (show Measurable (fun u : ℝ => u / (u ^ 2 + ε ^ 2)) by fun_prop).aestronglyMeasurable
  have hj : Integrable (fun u => φ u * low u * (u ^ 2 / (u ^ 2 + ε ^ 2))) := by
    apply (low_integrable hφ).mul_bdd (c := 1)
    · exact (show Measurable (fun u : ℝ => u ^ 2 / (u ^ 2 + ε ^ 2)) by fun_prop).aestronglyMeasurable
    refine .of_forall fun u => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ (by nlinarith) (by positivity)
  rw [← integral_sub hi hj]
  apply integral_congr_ae
  refine .of_forall fun u => ?_
  dsimp only [oddKernel]
  rw [show Real.exp (-u) = 1 - u * low u by rw [low_mul]; ring]
  ring

/-- The full even kernel identity on compactly supported smooth tests, in the
Abel sense. The sign compensates for using D(D²−1)ⁿ on tests. -/
theorem kernel_identity (hφ : Test R φ) (n : ℕ) :
    Tendsto (fun ε => ∫ u, oddKernel ε u * (Real.exp (-u) * kernelOp n φ u))
      (𝓝[>] 0) (𝓝 ((-1 : ℝ) ^ (n + 1) * spectrum n φ)) := by
  have ht := hφ.kernelOp_test n
  have he := (abel_tendsto ht).sub (correction_tendsto ht)
  rw [low_integral ht] at he
  simp only [sine_kernelOp hφ, decay_kernelOp hφ, integral_const_mul] at he
  unfold spectrum
  rw [mul_add, pow_succ, mul_neg_one, neg_mul, neg_mul, ← sub_eq_add_neg]
  simp only [pow_succ, mul_neg_one, neg_mul] at he
  refine he.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with e he'
  exact (abel_split ht he').symm

end Stacks.Even
end
