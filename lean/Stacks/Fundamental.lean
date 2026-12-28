-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Stacks.CausalOperator

@[expose] public noncomputable section

namespace Stacks.Fundamental

open MeasureTheory Set Filter Topology
open scoped ContDiff Convolution

/-! ### Support and local integrability of the causal inverse -/

theorem convolution_nonpos {f h : ℝ → ℝ}
    (hf : ∀ x ≤ 0, f x = 0) (hh : ∀ x ≤ 0, h x = 0) (x : ℝ) (hx : x ≤ 0) :
    (f ⋆ h) x = 0 := by
  change (∫ y, f y * h (x - y)) = 0
  have he : (fun y => f y * h (x - y)) = (0 : ℝ → ℝ) := by
    funext y
    rcases le_total y 0 with hy | hy
    · rw [hf y hy, zero_mul, Pi.zero_apply]
    · rw [hh _ (sub_nonpos.mpr (hx.trans hy)), mul_zero, Pi.zero_apply]
  rw [he]
  simp

theorem g_nonpos (L : ℕ) (x : ℝ) (hx : x ≤ 0) : Odd.g L x = 0 := by
  have hφ (s : ℝ) (y : ℝ) (hy : y ≤ 0) : Odd.phi L s y = 0 := by
    simp [Odd.phi, hy.not_gt]
  have hh (y : ℝ) (hy : y ≤ 0) : Odd.heaviside y = 0 := by
    simp [Odd.heaviside, Odd.step, hy.not_gt]
  exact convolution_nonpos (hφ 1) (convolution_nonpos hh (hφ (-1))) x hx

theorem tail_nonpos (x : ℝ) (hx : x ≤ 0) : Odd.tail x = 0 := by
  simp [Odd.tail, hx.not_gt]

theorem tail_g_nonpos (L : ℕ) (x : ℝ) (hx : x ≤ 0) :
    (Odd.tail ⋆ Odd.g L) x = 0 :=
  convolution_nonpos tail_nonpos (g_nonpos L) x hx

theorem locallyIntegrable_of_damp {p : ℝ} {f : ℝ → ℝ} (hf : Integrable (Odd.damp p f)) :
    LocallyIntegrable f volume := by
  have he : (fun x => Real.exp (p * x) * Odd.damp p f x) = f := by
    funext x
    rw [Odd.damp, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  exact he ▸ hf.locallyIntegrable.continuous_mul
    (show Continuous (fun x : ℝ => Real.exp (p * x)) by fun_prop)

theorem g_locallyIntegrable {L : ℕ} (hl : 1 ≤ L) : LocallyIntegrable (Odd.g L) volume :=
  locallyIntegrable_of_damp (Odd.laplace_g hl (by norm_num : (1 : ℝ) < 2)).1

theorem tail_locallyIntegrable : LocallyIntegrable Odd.tail volume :=
  locallyIntegrable_of_damp (Odd.laplace_causal (by norm_num : (1 : ℝ) < 2)).1

theorem tail_g_locallyIntegrable {L : ℕ} (hl : 1 ≤ L) :
    LocallyIntegrable (Odd.tail ⋆ Odd.g L) volume := by
  have hp : (1 : ℝ) < 2 := by norm_num
  exact locallyIntegrable_of_damp
    (Odd.laplace_convolution (Odd.laplace_causal hp).1 (Odd.laplace_g hl hp).1).1

theorem kernel_nonpos (L : ℕ) (x : ℝ) (hx : x ≤ 0) :
    Odd.g L x + (Odd.tail ⋆ Odd.g L) x = 0 := by
  rw [g_nonpos L x hx, tail_g_nonpos L x hx, add_zero]

theorem kernel_locallyIntegrable {L : ℕ} (hl : 1 ≤ L) :
    LocallyIntegrable (fun x => Odd.g L x + (Odd.tail ⋆ Odd.g L) x) volume :=
  (g_locallyIntegrable hl).add (tail_g_locallyIntegrable hl)

/-! ### Real Laplace uniqueness from moments on the unit interval -/

private theorem expNeg_image :
    (fun x : ℝ => Real.exp (-x)) '' Ioi 0 = Ioo 0 1 := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_neg_of_pos hx)⟩
  · intro hy
    exact ⟨-Real.log y, neg_pos.mpr (Real.log_neg hy.1 hy.2), by
      simp only [neg_neg, Real.exp_log hy.1]⟩

private theorem expNeg_deriv (x : ℝ) (_ : x ∈ Ioi (0 : ℝ)) :
    HasDerivWithinAt (fun t => Real.exp (-t)) (-Real.exp (-x)) (Ioi 0) x := by
  simpa using ((hasDerivAt_id' x).neg.exp.hasDerivWithinAt (s := Ioi 0))

private theorem expNeg_inj : InjOn (fun x : ℝ => Real.exp (-x)) (Ioi 0) :=
  fun _ _ _ _ h => neg_injective (Real.exp_injective h)

private theorem integral_expNeg (u : ℝ → ℝ) :
    (∫ y in Ioo (0 : ℝ) 1, u y) = ∫ x in Ioi (0 : ℝ), Real.exp (-x) * u (Real.exp (-x)) := by
  rw [← expNeg_image, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    expNeg_deriv expNeg_inj]
  simp [smul_eq_mul]

/-- The substitution y = exp(-x) turns the Laplace samples at n + 2 into the
ordinary moments of y f(-log y). -/
theorem ae_zero_of_laplace {f : ℝ → ℝ} (hs : ∀ x ≤ 0, f x = 0)
    (hi : Integrable (Odd.damp 2 f)) (hm : ∀ n : ℕ, Odd.laplace (n + 2) f = 0) :
    ∀ᵐ x, f x = 0 := by
  let u : ℝ → ℝ := fun y => y * f (-Real.log y)
  have he (x : ℝ) : Real.exp (-x) * u (Real.exp (-x)) = Odd.damp 2 f x := by
    dsimp [u, Odd.damp]
    rw [Real.log_exp, neg_neg, ← mul_assoc, ← Real.exp_add, show -x + -x = -(2 * x) by ring]
  have hu : IntegrableOn u (Ioo 0 1) := by
    rw [← expNeg_image, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      expNeg_deriv expNeg_inj]
    simpa only [abs_neg, Real.abs_exp, smul_eq_mul, he] using
      (show IntegrableOn (Odd.damp 2 f) (Ioi 0) from hi.integrableOn)
  have hzero (p : ℝ) (x : ℝ) (hx : x ∉ Ioi (0 : ℝ)) : Odd.damp p f x = 0 := by
    rw [Odd.damp, hs x (le_of_not_gt hx), mul_zero]
  have hmoment (n : ℕ) : Even.moment 0 1 u n = 0 := by
    refine Eq.trans ?_ (hm n)
    rw [Even.moment, integral_expNeg, Odd.laplace,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (hzero _)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [mul_left_comm, he, Odd.damp, Odd.damp, ← Real.exp_natCast_mul, ← mul_assoc,
      ← Real.exp_add, show (n : ℝ) * -x + -(2 * x) = -((n + 2) * x) by ring]
  have hz := Even.ae_eq_zero_of_moments hu hmoment
  have hn : (∫ x, ‖Odd.damp 2 f x‖) = 0 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := Ioi (0 : ℝ)) (f := fun x => ‖Odd.damp 2 f x‖)
      (fun x hx => by rw [hzero 2 x hx, norm_zero])]
    calc
      _ = ∫ y in Ioo (0 : ℝ) 1, ‖u y‖ := by
        rw [integral_expNeg]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        dsimp only
        rw [← he, norm_mul, Real.norm_eq_abs, Real.abs_exp]
      _ = 0 := by
        refine Eq.trans (integral_congr_ae (g := fun _ => (0 : ℝ)) ?_) (integral_zero _ _)
        filter_upwards [hz] with y hy
        rw [hy, norm_zero]
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun _ => norm_nonneg _) hi.norm).mp hn] with x hx
  exact (mul_eq_zero.mp (norm_eq_zero.mp hx)).resolve_left (Real.exp_pos _).ne'

/-- Equality of real Laplace transforms determines causal functions up to null sets. -/
theorem ae_eq_of_laplace {f g : ℝ → ℝ} (hf : ∀ x ≤ 0, f x = 0) (hg : ∀ x ≤ 0, g x = 0)
    (hi : ∀ p : ℝ, 1 < p → Integrable (Odd.damp p f) ∧ Integrable (Odd.damp p g) ∧
      Odd.laplace p f = Odd.laplace p g) : f =ᵐ[volume] g := by
  have he (p : ℝ) : Odd.damp p (f - g) = Odd.damp p f - Odd.damp p g := by
    funext x
    simp only [Odd.damp, Pi.sub_apply, mul_sub]
  have h₂ := hi 2 (by norm_num)
  have hint : Integrable (Odd.damp 2 (f - g)) := by
    rw [he]
    exact h₂.1.sub h₂.2.1
  have hm (n : ℕ) : Odd.laplace (n + 2) (f - g) = 0 := by
    obtain ⟨h₁, h₂, h₃⟩ := hi (n + 2) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    rw [Odd.laplace, he]
    exact (integral_sub h₁ h₂).trans (sub_eq_zero.mpr h₃)
  have hs (x : ℝ) (hx : x ≤ 0) : (f - g) x = 0 := by
    rw [Pi.sub_apply, hf x hx, hg x hx, sub_zero]
  filter_upwards [ae_zero_of_laplace hs hint hm] with x hx
  exact sub_eq_zero.mp hx

/-! ### The convolution powers of causal sinh -/

def causalSinh (x : ℝ) : ℝ := if 0 < x then Real.sinh x else 0

/-- Index n denotes n + 1 factors. This avoids using a function for the Dirac mass. -/
def sinhPower : ℕ → ℝ → ℝ
  | 0 => causalSinh
  | n + 1 => sinhPower n ⋆ causalSinh

theorem causalSinh_nonpos (x : ℝ) (hx : x ≤ 0) : causalSinh x = 0 :=
  ite_eq_right hx.not_gt

theorem sinhPower_nonpos (n : ℕ) : ∀ x ≤ 0, sinhPower n x = 0 := by
  induction n with
  | zero => exact causalSinh_nonpos
  | succ n ih => exact convolution_nonpos ih causalSinh_nonpos

theorem laplace_causalSinh {p : ℝ} (hp : 1 < p) :
    Integrable (Odd.damp p causalSinh) ∧
      Odd.laplace p causalSinh = 1 / (p ^ 2 - 1) := by
  have h₁ : 0 < p - 1 := by linarith
  have h₂ : 0 < p + 1 := by linarith
  have he : Odd.damp p causalSinh = fun x => (1 / 2 : ℝ) *
      (Odd.damp (p - 1) Odd.heaviside x - Odd.damp (p + 1) Odd.heaviside x) := by
    funext x
    by_cases hx : 0 < x
    · simp only [causalSinh, Odd.damp, Odd.heaviside, Odd.step, ite_eq_left hx, mul_one,
        Real.sinh_eq, show -((p - 1) * x) = -(p * x) + x by ring,
        show -((p + 1) * x) = -(p * x) + -x by ring, Real.exp_add]
      ring
    · simp [causalSinh, Odd.damp, Odd.heaviside, Odd.step, hx]
  have hi := Odd.damp_heaviside_integrable h₁
  have hj := Odd.damp_heaviside_integrable h₂
  rw [Odd.laplace, he, integral_const_mul, integral_sub hi hj]
  refine ⟨(hi.sub hj).const_mul _, ?_⟩
  change _ * (Odd.laplace (p - 1) Odd.heaviside - Odd.laplace (p + 1) Odd.heaviside) = _
  rw [Odd.laplace_heaviside h₁, Odd.laplace_heaviside h₂,
    show p ^ 2 - 1 = (p - 1) * (p + 1) by ring]
  field_simp
  ring

theorem laplace_sinhPower (n : ℕ) {p : ℝ} (hp : 1 < p) :
    Integrable (Odd.damp p (sinhPower n)) ∧
      Odd.laplace p (sinhPower n) = (1 / (p ^ 2 - 1)) ^ (n + 1) := by
  have hs := laplace_causalSinh hp
  induction n with
  | zero => simpa [sinhPower] using hs
  | succ n ih =>
    obtain ⟨hi, he⟩ := Odd.laplace_convolution ih.1 hs.1
    exact ⟨hi, by rw [sinhPower, he, ih.2, hs.2, pow_succ _ (n + 1)]⟩

theorem laplace_kernel {L : ℕ} (hl : 1 ≤ L) {p : ℝ} (hp : 1 < p) :
    Integrable (Odd.damp p (fun x => Odd.g L x + (Odd.tail ⋆ Odd.g L) x)) ∧
      Odd.laplace p (fun x => Odd.g L x + (Odd.tail ⋆ Odd.g L) x) =
        (1 / (p ^ 2 - 1)) ^ L := by
  have hg := (Odd.laplace_g hl hp).1
  obtain ⟨hi, he⟩ := Odd.laplace_convolution (Odd.laplace_causal hp).1 hg
  have hd : Odd.damp p (fun x => Odd.g L x + (Odd.tail ⋆ Odd.g L) x) =
      Odd.damp p (Odd.g L) + Odd.damp p (Odd.tail ⋆ Odd.g L) := by
    funext x
    simp only [Odd.damp, Pi.add_apply, mul_add]
  rw [Odd.laplace, hd]
  refine ⟨hg.add hi, (integral_add hg hi).trans ?_⟩
  change Odd.laplace p (Odd.g L) + Odd.laplace p (Odd.tail ⋆ Odd.g L) = _
  have ht : 0 < p ^ 2 - 1 := by nlinarith
  rw [he, div_pow, one_pow, eq_div_iff (pow_ne_zero L ht.ne')]
  calc
    _ = Odd.laplace p (Odd.g L) * (p ^ 2 - 1) ^ L * (1 + Odd.laplace p Odd.tail) := by ring
    _ = 1 := Odd.inverse_multiplier hl hp

theorem kernel_ae_eq_sinhPower (n : ℕ) :
    (fun x => Odd.g (n + 1) x + (Odd.tail ⋆ Odd.g (n + 1)) x) =ᵐ[volume] sinhPower n := by
  apply ae_eq_of_laplace (kernel_nonpos _) (sinhPower_nonpos n)
  intro p hp
  obtain ⟨hi, he⟩ := laplace_kernel (L := n + 1) (by omega) hp
  obtain ⟨hj, he'⟩ := laplace_sinhPower n hp
  exact ⟨hi, hj, he.trans he'.symm⟩

/-! ### Pairing with compactly supported smooth tests -/

theorem op_test (n : ℕ) {φ : ℝ → ℝ} (hc : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    ContDiff ℝ ∞ (Causal.op n φ) ∧ HasCompactSupport (Causal.op n φ) := by
  induction n with
  | zero => exact ⟨hc, hk⟩
  | succ n ih =>
    rw [Causal.op]
    exact ⟨(contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp ih.1).2).2.sub ih.1,
      ih.2.deriv.deriv.sub ih.2⟩

/-- Green's identity on the half-line starting at y. The boundary term is
the test value because sinh(0) = 0 and cosh(0) = 1. -/
theorem causalSinh_inverse (y : ℝ) {φ : ℝ → ℝ} (hc : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    (∫ x, causalSinh (x - y) * (deriv (deriv φ) x - φ x)) = φ y := by
  let F : ℝ → ℝ := fun x => Real.sinh (x - y) * deriv φ x - Real.cosh (x - y) * φ x
  obtain ⟨hd, hc'⟩ := contDiff_infty_iff_deriv.mp hc
  have hd' := (contDiff_infty_iff_deriv.mp hc').1
  have hF : ContDiff ℝ ∞ F := by
    have hs : ContDiff ℝ ∞ (fun x : ℝ => x - y) := contDiff_id.sub contDiff_const
    exact (hs.sinh.mul hc').sub (hs.cosh.mul hc)
  have hK : HasCompactSupport F :=
    (hk.deriv.mul_left (f := fun x => Real.sinh (x - y))).sub
      (hk.mul_left (f := fun x => Real.cosh (x - y)))
  have hD (x : ℝ) : deriv F x = Real.sinh (x - y) * (deriv (deriv φ) x - φ x) := by
    have hs := (hasDerivAt_id' x).sub_const y
    have h := (hs.sinh.mul (hd' x).hasDerivAt).sub (hs.cosh.mul (hd x).hasDerivAt)
    refine h.deriv.trans ?_
    ring
  have he : (fun x => causalSinh (x - y) * (deriv (deriv φ) x - φ x)) =
      (Ioi y).indicator (deriv F) := by
    funext x
    by_cases hx : y < x
    · rw [indicator_of_mem (mem_Ioi.mpr hx), hD, causalSinh, ite_eq_left (sub_pos.mpr hx)]
    · rw [indicator_of_notMem (show x ∉ Ioi y from hx), causalSinh,
        ite_eq_right (mt sub_pos.mp hx), zero_mul]
  rw [he, integral_indicator measurableSet_Ioi,
    HasCompactSupport.integral_Ioi_deriv_eq (hF.of_le (by simp)) hK]
  simp [F]

/-- The two damping factors combine into a function of the outer variable.
Multiplying the test by the reciprocal exponential preserves compact support. -/
theorem integrable_convolution_test {p : ℝ} {f g ψ : ℝ → ℝ}
    (hf : Integrable (Odd.damp p f)) (hg : Integrable (Odd.damp p g))
    (hc : Continuous ψ) (hk : HasCompactSupport ψ) :
    Integrable (fun z : ℝ × ℝ => f z.2 * g (z.1 - z.2) * ψ z.1)
      (volume.prod volume) := by
  let u := fun x => Real.exp (p * x) * ψ x
  have hu : Continuous u := by unfold u; fun_prop
  have hku : HasCompactSupport u := hk.mul_left (f := fun x => Real.exp (p * x))
  obtain ⟨C, hC⟩ := hku.exists_bound_of_continuous hu
  have hi : Integrable (fun z : ℝ × ℝ => Odd.damp p f z.2 * Odd.damp p g (z.1 - z.2))
      (volume.prod volume) := hf.convolution_integrand (ContinuousLinearMap.lsmul ℝ ℝ) hg
  refine (hi.mul_bdd (hu.comp continuous_fst).aestronglyMeasurable
    (Eventually.of_forall fun z => hC z.1)).congr ?_
  filter_upwards with z
  change Odd.damp p f z.2 * Odd.damp p g (z.1 - z.2) * u z.1 = _
  dsimp [u, Odd.damp]
  calc
    _ = (Real.exp (-(p * z.2)) * Real.exp (-(p * (z.1 - z.2))) * Real.exp (p * z.1)) *
        (f z.2 * g (z.1 - z.2) * ψ z.1) := by ring
    _ = _ := by
      rw [← Real.exp_add, ← Real.exp_add,
        show -(p * z.2) + -(p * (z.1 - z.2)) + p * z.1 = 0 by ring,
        Real.exp_zero, one_mul]

theorem convolution_test {p : ℝ} {f g ψ : ℝ → ℝ}
    (hf : Integrable (Odd.damp p f)) (hg : Integrable (Odd.damp p g))
    (hc : Continuous ψ) (hk : HasCompactSupport ψ) :
    (∫ x, (f ⋆ g) x * ψ x) = ∫ y, f y * ∫ x, g (x - y) * ψ x := by
  calc
    _ = ∫ x, ∫ y, f y * g (x - y) * ψ x := by
      simp_rw [integral_mul_const]
      rfl
    _ = ∫ y, ∫ x, f y * g (x - y) * ψ x :=
      integral_integral_swap (integrable_convolution_test hf hg hc hk)
    _ = _ := by simp_rw [mul_assoc, integral_const_mul]

/-- Each causal sinh factor cancels one application of D² − 1. -/
theorem sinhPower_inverse (n : ℕ) {φ : ℝ → ℝ} (hc : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    (∫ x, sinhPower n x * Causal.op (n + 1) φ x) = φ 0 := by
  induction n with
  | zero =>
    simpa only [sinhPower, Causal.op, Pi.sub_apply, sub_zero] using causalSinh_inverse 0 hc hk
  | succ n ih =>
    have hp : (1 : ℝ) < 2 := by norm_num
    obtain ⟨hc₁, hk₁⟩ := op_test (n + 1) hc hk
    obtain ⟨hc₂, hk₂⟩ := op_test (n + 1 + 1) hc hk
    rw [sinhPower, convolution_test (laplace_sinhPower n hp).1 (laplace_causalSinh hp).1
      hc₂.continuous hk₂]
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun y => ?_)) ih
    exact congrArg (sinhPower n y * ·) (causalSinh_inverse y hc₁ hk₁)

/-- Full-line fundamental solution identity for the odd-dimensional kernel. -/
theorem inverse {L : ℕ} (hl : 1 ≤ L) {φ : ℝ → ℝ}
    (hc : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    (∫ x, (Odd.g L x + (Odd.tail ⋆ Odd.g L) x) * Causal.op L φ x) = φ 0 := by
  cases L with
  | zero => omega
  | succ n =>
    refine Eq.trans (integral_congr_ae ?_) (sinhPower_inverse n hc hk)
    filter_upwards [kernel_ae_eq_sinhPower n] with x hx
    exact congrArg (· * Causal.op (n + 1) φ x) hx

end Stacks.Fundamental
