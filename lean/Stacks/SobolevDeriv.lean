-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.Regular
public import Stacks.SobolevFourier

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped FourierTransform
namespace Stacks.Sobolev

open scoped SchwartzMap ContDiff Real

def spectrum (f : ℝ → ℝ) := 𝓕 (fun x => (f x : ℂ))
def symbol (k : ℝ) : ℂ := 2 * π * Complex.I * k

def Weight (s : ℕ) (f : ℝ → ℝ) : Prop :=
  Integrable (fun k : ℝ => (1 + |k|)^s * ‖spectrum f k‖^2)

variable {f : ℝ → ℝ} {s : ℕ} {R : ℝ}

theorem test_deriv {φ : ℝ → ℝ} (hc : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ)
    (k : ℝ) :
    𝓕⁻ (fun x => Complex.ofReal (deriv φ x)) k =
      -(symbol k * 𝓕⁻ (fun x => (φ x : ℂ)) k) := by
  have h := contDiff_infty_iff_deriv.mp hc
  have he : deriv (fun x => (φ x : ℂ)) = fun x => Complex.ofReal (deriv φ x) :=
    funext fun x => (h.1 x).hasDerivAt.ofReal_comp.deriv
  have hi : Integrable (fun x => (φ x : ℂ)) :=
    (hc.continuous.integrable_of_hasCompactSupport hs).ofReal
  have hd : Differentiable ℝ (fun x => (φ x : ℂ)) :=
    fun x => (h.1 x).hasDerivAt.ofReal_comp.differentiableAt
  have hi' : Integrable (deriv (fun x => (φ x : ℂ))) := by
    rw [he]
    exact (h.2.continuous.integrable_of_hasCompactSupport hs.deriv).ofReal
  rw [Real.fourierInv_eq_fourier_neg, Real.fourierInv_eq_fourier_neg,
    ← he, Real.fourier_deriv hi hd hi']
  simp [symbol]

theorem inverse_weak (hi : Integrable f) {u : LineL2}
    (hu : ⇑u =ᵐ[volume] fun k => symbol k * spectrum f k)
    {φ : ℝ → ℝ} (hc : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) :
    (∫ x, φ x • (𝓕⁻ u : LineL2) x) = ↑(-(∫ x, deriv φ x * f x)) := by
  have hd := (contDiff_infty_iff_deriv.mp hc).2
  simp only [Complex.real_smul, Complex.ofReal_neg, ← integral_complex_ofReal, Complex.ofReal_mul]
  change (∫ x, test hc hs x * (𝓕⁻ u : LineL2) x) =
    -(∫ x, test hd hs.deriv x * (f x : ℂ))
  rw [inverse_pair, transform_pair (g := fun x => (f x : ℂ)) hi.ofReal (test hd hs.deriv), ← integral_neg]
  apply integral_congr_ae
  filter_upwards [hu] with k hk
  change 𝓕⁻ (fun x => (φ x : ℂ)) k * u k =
    -(𝓕⁻ (fun x => Complex.ofReal (deriv φ x)) k * spectrum f k)
  rw [test_deriv hc hs, hk]
  ring

/-- Real-valuedness follows by testing the imaginary part. -/
theorem derivative (hs : Even.Supported R f) (hi : Integrable f)
    (h : MemLp (fun k => symbol k * spectrum f k) 2 volume) :
    ∃ b : ℝ → ℝ, Even.Supported R b ∧ Integrable b ∧ MemLp b 2 volume ∧
      Even.WeakDerivative 1 f b ∧ spectrum b =ᵐ[volume] fun k => symbol k * spectrum f k := by
  let u : LineL2 := h.toLp _
  let v : LineL2 := 𝓕⁻ u
  let b := fun x => (v x).re
  have hb : MemLp b 2 volume := (Lp.memLp v).re
  have hpair (φ : ℝ → ℝ) (hc : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
      (∫ x, φ x • v x) = ↑(-(∫ x, deriv φ x * f x)) :=
    inverse_weak hi (u := u) h.coeFn_toLp hc hk
  have hint (φ : ℝ → ℝ) (hc : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
      Integrable (fun x => φ x • v x) :=
    ((Lp.memLp v).locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
      hc.continuous hk
  have hd : Even.WeakDerivative 1 f b := by
    intro φ hc hk
    have e := (integral_re (hint φ hc hk)).trans (congrArg RCLike.re (hpair φ hc hk))
    simpa [b, iteratedDeriv_one, Complex.real_smul] using e
  have hsb := hd.supported hs (hb.locallyIntegrable (by norm_num))
  have hib := hsb.integrable (hb.locallyIntegrable (by norm_num))
  refine ⟨b, hsb, hib, hb, hd, ?_⟩
  have him : ∀ᵐ x, (v x).im = 0 := by
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((Lp.memLp v).im.locallyIntegrable (by norm_num))
    intro φ hc hk
    have e := (integral_im (hint φ hc hk)).trans (congrArg RCLike.im (hpair φ hc hk))
    simpa [Complex.real_smul] using e
  have hv : ⇑v =ᵐ[volume] (fun x => (b x : ℂ)) := by
    filter_upwards [him] with x hx
    exact Complex.ext rfl (by simp [hx])
  have he := fourier_coe hib.ofReal hv
  rw [show (𝓕 v : LineL2) = u from FourierTransform.fourier_fourierInv_eq u] at he
  exact he.symm.trans h.coeFn_toLp

theorem spectrum_continuous (hi : Integrable f) : Continuous (spectrum f) :=
  continuous_transform (g := fun x => (f x : ℂ)) hi.ofReal

theorem weighted_symbol {t : ℕ} (hi : Integrable f) (hw : Weight s f) (ht : t + 2 ≤ s) :
    Integrable (fun k : ℝ => (1 + |k|)^t * ‖symbol k * spectrum f k‖^2) := by
  have hc := spectrum_continuous hi
  have hd : Continuous symbol := by unfold symbol; fun_prop
  refine (Integrable.const_mul hw ((2 * π)^2)).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards with k
  rw [Real.norm_of_nonneg (by positivity), norm_mul, mul_pow]
  have h : ‖symbol k‖ ≤ 2 * π * (1 + |k|) := by
    simp only [symbol, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_ofNat]
    gcongr
    linarith
  calc
    _ ≤ (1 + |k|)^t * ((2 * π * (1 + |k|))^2 * ‖spectrum f k‖^2) := by gcongr
    _ = (2 * π)^2 * ((1 + |k|)^(t+2) * ‖spectrum f k‖^2) := by ring
    _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (abs_nonneg _)

theorem step {t : ℕ} (hs : Even.Supported R f) (hi : Integrable f)
    (hw : Weight s f) (ht : t + 2 ≤ s) :
    ∃ b, Even.Supported R b ∧ Integrable b ∧ MemLp b 2 volume ∧
      Even.WeakDerivative 1 f b ∧ Weight t b := by
  have hc := spectrum_continuous hi
  have hd : Continuous symbol := by unfold symbol; fun_prop
  have h : MemLp (fun k => symbol k * spectrum f k) 2 volume := by
    apply (memLp_two_iff_integrable_sq_norm (hd.mul hc).aestronglyMeasurable).2
    simpa using weighted_symbol (t := 0) hi hw (by omega)
  obtain ⟨b, hb, ib, mb, db, eb⟩ := derivative hs hi h
  refine ⟨b, hb, ib, mb, db, (weighted_symbol hi hw ht).congr ?_⟩
  filter_upwards [eb] with k hk
  rw [hk]

theorem chain {a b : ℝ → ℝ} {n : ℕ} (ha : Even.WeakDerivative 1 f a)
    (hb : Even.WeakDerivative n a b) : Even.WeakDerivative (n+1) f b := by
  intro φ hc hk
  have ht : ContDiff ℝ ∞ (iteratedDeriv n φ) ∧ HasCompactSupport (iteratedDeriv n φ) := by
    clear hb
    induction n with
    | zero => simpa using And.intro hc hk
    | succ n ih =>
      rw [iteratedDeriv_succ]
      exact ⟨(contDiff_infty_iff_deriv.mp ih.1).2, ih.2.deriv⟩
  rw [hb φ hc hk, ha _ ht.1 ht.2, iteratedDeriv_one, iteratedDeriv_succ, pow_succ]
  ring

theorem odd (j : ℕ) (hs : Even.Supported R f) (hi : Integrable f) (h2 : MemLp f 2 volume)
    (hw : Weight s f) (hj : 2 * j ≤ s) :
    ∃ b, MemLp b 2 volume ∧ Even.WeakDerivative j f b := by
  induction j generalizing f s with
  | zero => exact ⟨f, h2, fun φ _ _ => by simp⟩
  | succ j ih =>
    obtain ⟨a, ha, ia, ma, da, wa⟩ := step (t := 2*j) hs hi hw (by omega)
    obtain ⟨b, mb, db⟩ := ih ha ia ma wa le_rfl
    exact ⟨b, mb, chain da db⟩

end Stacks.Sobolev
