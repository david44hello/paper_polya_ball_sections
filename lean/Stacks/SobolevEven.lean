-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.Regular
public import Stacks.SobolevEmbedding

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped FourierTransform
namespace Stacks.Sobolev

open scoped ContDiff
variable {f a : ℝ → ℝ} {R : ℝ} {s t : ℕ}

theorem Weight.lower (hw : Weight s f) (hi : Integrable f) (ht : t ≤ s) : Weight t f := by
  have hc := spectrum_continuous hi
  apply Integrable.mono' hw (Continuous.aestronglyMeasurable (by fun_prop))
  filter_upwards with k
  rw [Real.norm_of_nonneg (by positivity)]
  gcongr
  exact le_add_of_nonneg_right (abs_nonneg _)

theorem spectrum_sub (hi : Integrable f) (ia : Integrable a) (k : ℝ) :
    spectrum (f - a) k = spectrum f k - spectrum a k := by
  unfold spectrum
  rw [Real.fourier_eq, Real.fourier_eq, Real.fourier_eq, ← integral_sub]
  · simp only [Pi.sub_apply, Complex.ofReal_sub, smul_sub]
  · exact (Real.fourierIntegral_convergent_iff k).2 hi.ofReal
  · exact (Real.fourierIntegral_convergent_iff k).2 ia.ofReal

theorem Weight.sub (hw : Weight s f) (wa : Weight s a)
    (hi : Integrable f) (ia : Integrable a) : Weight s (f - a) := by
  have hc := spectrum_continuous (hi.sub ia)
  apply ((Integrable.add hw wa).const_mul 2).mono' (Continuous.aestronglyMeasurable (by fun_prop))
  filter_upwards with k
  simp only [Pi.add_apply]
  rw [Real.norm_of_nonneg (by positivity), spectrum_sub hi ia]
  have h : ‖spectrum f k - spectrum a k‖^2 ≤ 2 * (‖spectrum f k‖^2 + ‖spectrum a k‖^2) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
    nlinarith [sq_nonneg (‖spectrum f k‖ - ‖spectrum a k‖)]
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (1 + |k|)^s)).trans_eq (by ring)

/-- Bound the exponential on the support of the reflected input. -/
theorem conjugate_mem (hR : 0 < R) (hs : Even.Supported R f) (h4 : MemLp f 4 volume) :
    MemLp (Even.conjugateInput f) 4 volume := by
  have hr : MemLp (fun x => f (-x)) 4 volume :=
    h4.comp_measurePreserving (Measure.measurePreserving_neg volume)
  apply (hr.norm.const_mul (Real.exp R)).mono'
    (Real.continuous_exp.aestronglyMeasurable.mul hr.aestronglyMeasurable)
  filter_upwards [hs.conjugateInput] with x hx
  change ‖Even.conjugateInput f x‖ ≤ Real.exp R * ‖f (-x)‖
  by_cases h : x ∈ Icc (-R) R
  · rw [Even.conjugateInput, norm_mul, Real.norm_of_nonneg (Real.exp_pos x).le]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h.2) (norm_nonneg _)
  · rw [hx h, norm_zero]
    exact mul_nonneg (zero_le_one.trans (Real.one_le_exp hR.le)) (norm_nonneg _)

/-- One weak product rule, including the sign contributed by reflection. -/
theorem conjugate_step (hi : Integrable f) (ia : Integrable a)
    (ha : Even.WeakDerivative 1 f a) :
    Even.WeakDerivative 1 (Even.conjugateInput f) (Even.conjugateInput (f - a)) := by
  intro φ hc hk
  let ψ : ℝ → ℝ := fun x => Real.exp (-x) * φ (-x)
  have hψ : ContDiff ℝ ∞ ψ := by unfold ψ; fun_prop
  have kψ : HasCompactSupport ψ :=
    (hk.comp_homeomorph (Homeomorph.neg ℝ)).mul_left (f := fun x => Real.exp (-x))
  have dψ (x : ℝ) : deriv ψ x = -ψ x - Real.exp (-x) * deriv φ (-x) := by
    have hd := (contDiff_infty_iff_deriv.mp hc).1 (-x)
    have he := (hasDerivAt_id' x).neg
    have e := (he.exp.fun_mul (hd.hasDerivAt.comp x he)).deriv
    simpa [ψ, Function.comp_def, sub_eq_add_neg] using e
  have i₁ : Integrable (fun x => ψ x * f x) :=
    hi.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hψ.continuous kψ
  have i₂ : Integrable (fun x => ψ x * a x) :=
    ia.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hψ.continuous kψ
  have i₃ : Integrable (fun x => deriv ψ x * f x) :=
    hi.locallyIntegrable.integrable_smul_left_of_hasCompactSupport
      (contDiff_infty_iff_deriv.mp hψ).2.continuous kψ.deriv
  rw [iteratedDeriv_one, pow_one, neg_one_mul]
  calc
    _ = ∫ x, ψ x * f x - ψ x * a x := by
      rw [← integral_neg_eq_self (fun x => φ x * Even.conjugateInput (f - a) x) volume]
      simp only [Even.conjugateInput, ψ, Pi.sub_apply, neg_neg, mul_sub, mul_assoc, mul_left_comm]
    _ = ∫ x, ψ x * f x + deriv ψ x * f x := by
      rw [integral_sub i₁ i₂, ha ψ hψ kψ, iteratedDeriv_one, pow_one, neg_one_mul,
        sub_neg_eq_add, integral_add i₁ i₃]
    _ = _ := by
      rw [← integral_neg_eq_self (fun x => deriv φ x * Even.conjugateInput f x) volume,
        ← integral_neg]
      apply integral_congr_ae
      filter_upwards with x
      rw [dψ, Even.conjugateInput, neg_neg]
      ring

/-- Iterate the reflected product rule with the supported input f - Df.
Each step spends two powers of the Fourier weight. One power remains
at order zero, where the L⁴ embedding applies. -/
theorem even (n : ℕ) (hR : 0 < R) (hs : Even.Supported R f) (hi : Integrable f)
    (h2 : MemLp f 2 volume) (hw : Weight (2*n+1) f) :
    ∃ b, MemLp b 4 volume ∧ Even.WeakDerivative n (Even.conjugateInput f) b := by
  induction n generalizing f with
  | zero =>
    exact ⟨_, conjugate_mem hR hs (embedding _ hi h2 hw), fun φ _ _ => by simp⟩
  | succ n ih =>
    obtain ⟨a, ha, ia, ma, da, wa⟩ := step (t := 2*n+1) hs hi hw (by omega)
    have hs' : Even.Supported R (f - a) := by
      filter_upwards [hs, ha] with x hx hy h
      simp [hx h, hy h]
    have hw' := (hw.lower hi (show 2*n+1 ≤ 2*(n+1)+1 by omega)).sub wa hi ia
    obtain ⟨b, mb, db⟩ := ih hs' (hi.sub ia) (h2.sub ma) hw'
    exact ⟨b, mb, chain (conjugate_step hi ia da) db⟩

end Stacks.Sobolev
