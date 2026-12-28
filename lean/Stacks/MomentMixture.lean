-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.MomentBase

@[expose] public section
noncomputable section

open Drum Real
namespace Stacks.Moment

open MeasureTheory
variable (A : Domain) {q : ℕ}

/-- The length at residual energy t, chord half-length h and scale r. -/
def ell (q : ℕ) (t h r : ℝ) : ℝ :=
  √(((q : ℝ) - 1) / (q * t * (d A q / 12) * h^2 * r))

/-- Integration against μ at unit frequency, written as the defining
finite sum of iterated integrals. ν is the chord law. -/
def mu (q : ℕ) (ν ρ : Measure ℝ) (f : ℝ → ℝ) : ℝ :=
  coeff A q * ∑ i ∈ A.active 1, (A.leftOver 1 i ^ ((q : ℝ) / 2)) *
    ∫ h, ∫ r, f (ell A q (A.leftOver 1 i) h r) ∂ρ ∂ν

/-- At the published masses this is 5.5192 times the zeroth moment. -/
theorem mu_mass (q : ℕ) (ν ρ : Measure ℝ) :
    mu A q ν ρ (fun _ => 1) = ν.real Set.univ * ρ.real Set.univ * M A q 0 := by
  simp only [mu, integral_const, smul_eq_mul, mul_one, M, sub_zero, ← Finset.sum_mul]
  ring

/-- The published moment data. Absolute values allow the chord length
to be represented by a real variable without a separate support premise. -/
structure MixtureMoments (q : ℕ) (ν ρ : Measure ℝ) : Prop where
  inv_chord : (∫ h, |h|⁻¹ ∂ν) = chord q (1/2)
  chord_mean : (∫ h, |h| ∂ν) = chord q (-1/2)
  inv_scale : (∫ r, (√r)⁻¹ ∂ρ) = mMinus
  scale_mean : (∫ r, √r ∂ρ) = mPlus

variable {ν ρ : Measure ℝ}

theorem ell_eq (hq : 2 ≤ q) {t : ℝ} (ht : 0 < t) (h r : ℝ) :
    ell A q t h r = (factor A q * (√t)⁻¹ * |h|⁻¹) * (√r)⁻¹ := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq₀ : 0 < (q : ℝ) - 1 := by linarith
  have := dim_pos A q
  unfold ell factor
  rw [show (q : ℝ) * t * (d A q / 12) * h^2 * r =
    (q * (d A q / 12)) * (t * h^2 * r) by ring,
    ← div_div, Real.sqrt_div (by positivity),
    Real.sqrt_mul (by positivity : 0 ≤ t * h^2), Real.sqrt_mul ht.le,
    Real.sqrt_sq_eq_abs]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem ell_mean (hq : 2 ≤ q) (hm : MixtureMoments q ν ρ) {t : ℝ} (ht : 0 < t) :
    (∫ h, ∫ r, ell A q t h r ∂ρ ∂ν) =
      factor A q * (√t)⁻¹ * chord q (1/2) * mMinus := by
  simp_rw [ell_eq A hq ht, integral_const_mul, hm.inv_scale]
  rw [integral_mul_const, integral_const_mul, hm.inv_chord]

theorem ell_inv_mean (hq : 2 ≤ q) (hm : MixtureMoments q ν ρ) {t : ℝ} (ht : 0 < t) :
    (∫ h, ∫ r, (ell A q t h r)⁻¹ ∂ρ ∂ν) =
      (factor A q)⁻¹ * √t * chord q (-1/2) * mPlus := by
  have he (h r : ℝ) : (ell A q t h r)⁻¹ = (factor A q)⁻¹ * √t * |h| * √r := by
    rw [ell_eq A hq ht]
    simp only [mul_inv_rev, inv_inv]
    ring
  simp_rw [he, integral_const_mul, hm.scale_mean]
  rw [integral_mul_const, integral_const_mul, hm.chord_mean]

theorem mu_first (hq : 2 ≤ q) (hm : MixtureMoments q ν ρ) :
    mu A q ν ρ (fun l => l) / R A q = a A q := by
  unfold mu a M
  have he : (∑ i ∈ A.active 1, A.leftOver 1 i ^ ((q : ℝ) / 2) *
      ∫ h, ∫ r, ell A q (A.leftOver 1 i) h r ∂ρ ∂ν) =
      (factor A q * chord q (1/2) * mMinus) *
        ∑ i ∈ A.active 1, A.leftOver 1 i ^ ((q : ℝ) / 2 - 1/2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have ht := (A.leftOver_bounds hi).1
    rw [ell_mean A hq hm ht, Real.rpow_sub ht, Real.sqrt_eq_rpow, div_eq_mul_inv]
    ring
  rw [he]
  ring

theorem mu_reciprocal (hq : 2 ≤ q) (hm : MixtureMoments q ν ρ) :
    mu A q ν ρ (fun l => l⁻¹) / R A q = b A q := by
  unfold mu b M
  have he : (∑ i ∈ A.active 1, A.leftOver 1 i ^ ((q : ℝ) / 2) *
      ∫ h, ∫ r, (ell A q (A.leftOver 1 i) h r)⁻¹ ∂ρ ∂ν) =
      ((factor A q)⁻¹ * chord q (-1/2) * mPlus) *
        ∑ i ∈ A.active 1, A.leftOver 1 i ^ ((q : ℝ) / 2 - -1/2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have ht := (A.leftOver_bounds hi).1
    rw [ell_inv_mean A hq hm ht, neg_div, sub_neg_eq_add, Real.rpow_add ht, Real.sqrt_eq_rpow]
    ring
  rw [he]
  ring

/-- Recover the unnormalized moments for use in the separation estimate. -/
theorem mu_pair (hq : 2 ≤ q) (hm : MixtureMoments q ν ρ) :
    mu A q ν ρ (fun l => l) = R A q * a A q ∧
    mu A q ν ρ (fun l => l⁻¹) = R A q * b A q := by
  rw [mul_comm (R A q), mul_comm (R A q)]
  exact ⟨(div_eq_iff (R_pos A hq).ne').mp (mu_first A hq hm),
    (div_eq_iff (R_pos A hq).ne').mp (mu_reciprocal A hq hm)⟩

end Stacks.Moment
end
