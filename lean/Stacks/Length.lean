-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.MomentLaw
public import Stacks.Tangent

@[expose] public noncomputable section
open MeasureTheory Real Set Stacks.Scalar
namespace Stacks.Moment

/-- Integrate a pointwise estimate in the length and its reciprocal.
We allow the lower function to be merely nonnegative. -/
theorem integral_affine {μ : Measure ℝ} [IsFiniteMeasure μ]
    (Y L : ℝ → ℝ) (C D E : ℝ) (hL : Integrable L μ)
    (hi : Integrable (fun t => (L t)⁻¹) μ)
    (hp : ∀ᵐ t ∂μ, 0 ≤ Y t)
    (hb : ∀ᵐ t ∂μ, Y t ≤ C + D * L t + E * (L t)⁻¹) :
    ∫ t, Y t ∂μ ≤ C * μ.real univ + D * (∫ t, L t ∂μ) + E * ∫ t, (L t)⁻¹ ∂μ := by
  have hc : Integrable (fun _ => C) μ := integrable_const C
  have hd := hL.const_mul D
  have he := hi.const_mul E
  have hh := integral_mono_of_nonneg hp ((hc.add hd).add he) hb
  simp only [Pi.add_apply] at hh
  erw [integral_add (hc.add hd) he] at hh
  simp only [Pi.add_apply] at hh
  rw [integral_add hc hd,
    integral_const, smul_eq_mul, integral_const_mul, integral_const_mul, mul_comm _ C] at hh
  exact hh

variable (A : Domain) {q : ℕ}

theorem ell_integrable (hq : 2 ≤ q) {t : ℝ} (ht : 0 < t) (h : ℝ) :
    Integrable (fun r => ell A q t h r) rho ∧
    Integrable (fun r => (ell A q t h r)⁻¹) rho := by
  simp_rw [ell_eq A hq ht, mul_inv, inv_inv]
  exact ⟨(mixture_integrable hq).2.2.1.const_mul _, (mixture_integrable hq).2.2.2.const_mul _⟩

theorem outer_integrable (hq : 2 ≤ q) {t : ℝ} (ht : 0 < t) :
    Integrable (fun h => ∫ r, ell A q t h r ∂rho) (chordLaw q) ∧
    Integrable (fun h => ∫ r, (ell A q t h r)⁻¹ ∂rho) (chordLaw q) := by
  simp_rw [ell_eq A hq ht, mul_inv, inv_inv, integral_const_mul]
  exact ⟨((mixture_integrable hq).1.const_mul _).mul_const _,
    ((mixture_integrable hq).2.1.const_mul _).mul_const _⟩

theorem chord_affine (hq : 2 ≤ q) {t : ℝ} (ht : 0 < t)
    (Y : ℝ → ℝ) (C D E : ℝ) (hn : ∀ l : ℝ, 0 < l → 0 ≤ Y l)
    (hb : ∀ l : ℝ, 0 < l → Y l ≤ C + D*l + E*l⁻¹) :
    (∫ h, ∫ r, Y (ell A q t h r) ∂rho ∂chordLaw q) ≤
      C * 5.5192 + D * (∫ h, ∫ r, ell A q t h r ∂rho ∂chordLaw q) +
        E * ∫ h, ∫ r, (ell A q t h r)⁻¹ ∂rho ∂chordLaw q := by
  have hp := mixture_ell_pos A hq ht
  obtain ⟨hl,hi⟩ := outer_integrable A hq ht
  have hc : Integrable (fun _ => C * 5.5192) (chordLaw q) := integrable_const _
  have hd := hl.const_mul D
  have he := hi.const_mul E
  have hpoint : ∀ᵐ h ∂chordLaw q, (∫ r, Y (ell A q t h r) ∂rho) ≤
      C * 5.5192 + D * (∫ r, ell A q t h r ∂rho) +
        E * ∫ r, (ell A q t h r)⁻¹ ∂rho := by
    filter_upwards [hp] with h hh
    obtain ⟨h1,h2⟩ := ell_integrable A hq ht h
    rw [← rho_mass]
    exact integral_affine _ _ _ _ _ h1 h2
      (hh.mono fun r hr => hn _ hr) (hh.mono fun r hr => hb _ hr)
  have hnonneg : ∀ᵐ h ∂chordLaw q, 0 ≤ ∫ r, Y (ell A q t h r) ∂rho :=
    hp.mono fun _ hh => integral_nonneg_of_ae (hh.mono fun _ hr => hn _ hr)
  have hh := integral_mono_of_nonneg hnonneg ((hc.add hd).add he) hpoint
  simp only [Pi.add_apply] at hh
  erw [integral_add (hc.add hd) he] at hh
  simp only [Pi.add_apply] at hh
  rw [integral_add hc hd, integral_const,
    probReal_univ, one_smul, integral_const_mul, integral_const_mul] at hh
  exact hh

/-- Two integrations and the finite sum defining μ. -/
theorem mu_affine (hq : 2 ≤ q) (Y : ℝ → ℝ) (C D E : ℝ)
    (hn : ∀ l : ℝ, 0 < l → 0 ≤ Y l)
    (hb : ∀ l : ℝ, 0 < l → Y l ≤ C + D*l + E*l⁻¹) :
    mu A q (chordLaw q) rho Y ≤
      C * 5.5192 * M A q 0 + D * (R A q * a A q) + E * (R A q * b A q) := by
  obtain ⟨h1,h2⟩ := mu_pair A hq (mixtureMoments hq)
  rw [← h1, ← h2]
  unfold mu M
  simp only [sub_zero]
  rw [mul_left_comm (C*5.5192), mul_left_comm D, mul_left_comm E, ← mul_add, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (coeff_pos A q).le
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  have ht := (A.leftOver_bounds hi).1
  apply (mul_le_mul_of_nonneg_left (chord_affine A hq ht Y C D E hn hb)
    (Real.rpow_pos_of_pos ht _).le).trans_eq
  ring

/-- A tangent majorant optimized using the two moments. It integrates
without having to divide by the energy F when F vanishes. -/
theorem majorant {a b P Q F G : ℝ} (ha : 0 < a)
    (hpair : (P = 691 ∧ Q = 52) ∨ (P = 610 ∧ Q = 74))
    (ha2 : a^2 ≤ P) (hab : a*b ≤ Q) (hf : 0 ≤ F) (hg : 0 ≤ G) :
    ∃ D E : ℝ, (∀ l : ℝ, 0 < l →
      (F + √(F^2 + 4*l^2*F*G))/2 ≤ F/2 + D*l + E*l⁻¹) ∧
      F/2 * 5.5192 + D*a + E*b ≤ 14.9 * (F+G) := by
  have hp := lt_of_lt_of_le (sq_pos_of_pos ha) ha2
  let K : ℝ := 29.8
  have hk : 0 < K := by unfold K; norm_num
  let D := (P*F/(K*a) + K*a*G/P) / 2
  let E := K*a*F/(8*P)
  refine ⟨D,E,?_,?_⟩
  · intro l hl
    rcases hf.eq_or_lt with rfl | hf
    · simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul, add_zero,
        Real.sqrt_zero, zero_div]
      dsimp [D,E]
      positivity
    let u := √(F^2 + 4*l^2*F*G)
    let v := P*F*l/(K*a)
    have hv : 0 < v := by unfold v; positivity
    have hsq : u^2 = F^2 + 4*l^2*F*G := Real.sq_sqrt (by positivity)
    have hh : u ≤ v + (F^2 + 4*l^2*F*G) / (4*v) := by
      rw [← hsq, ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
      nlinarith only [sq_nonneg (u - 2*v)]
    change (F + u)/2 ≤ _
    apply (show (F+u)/2 ≤ (F+(v+(F^2 + 4*l^2*F*G)/(4*v)))/2 by linarith only [hh]).trans_eq
    dsimp [D,E,v]
    field_simp
    ring
  · have hcost : (5.5192:ℝ) + P/K + K*Q/(4*P) ≤ K := by
      unfold K
      rcases hpair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> norm_num
    have ht := mul_le_mul_of_nonneg_right hcost hf
    have he := mul_le_mul_of_nonneg_left hab (show 0 ≤ K*F/(4*P) by positivity)
    have hd := mul_le_mul_of_nonneg_left ha2 (show 0 ≤ K*G/P by positivity)
    dsimp [D,E]
    field_simp at ht he hd ⊢
    unfold K at *
    nlinarith only [ht, he, hd, mul_le_mul_of_nonneg_left ht ha.le,
      mul_le_mul_of_nonneg_left he ha.le, mul_le_mul_of_nonneg_left hd ha.le]

end Stacks.Moment
