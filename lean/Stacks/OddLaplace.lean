-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.OddConvolution

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Matrix

namespace Stacks.Odd


open scoped Convolution

/-- Exponential damping for the real Laplace transform. -/
def damp (p : ℝ) (f : ℝ → ℝ) (t : ℝ) := Real.exp (-(p * t)) * f t

def laplace (p : ℝ) (f : ℝ → ℝ) := ∫ t, damp p f t

variable {L : ℕ} {p s : ℝ}

theorem damp_convolution (p : ℝ) (f h : ℝ → ℝ) :
    damp p (f ⋆ h) = damp p f ⋆ damp p h := by
  funext t
  change Real.exp (-(p * t)) * (∫ r, f r * h (t - r)) =
    ∫ r, damp p f r * damp p h (t - r)
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  simp only [damp]
  rw [mul_mul_mul_comm (Real.exp _) (f r), ← Real.exp_add]
  ring_nf

theorem laplace_convolution {f h : ℝ → ℝ}
    (hf : Integrable (damp p f)) (hh : Integrable (damp p h)) :
    Integrable (damp p (f ⋆ h)) ∧ laplace p (f ⋆ h) = laplace p f * laplace p h := by
  unfold laplace
  rw [damp_convolution]
  exact ⟨hf.integrable_convolution _ hh, integral_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hf hh⟩

theorem laplace_phi (hL : 1 ≤ L) (hs : s < p) :
    laplace p (phi L s) = (1 / (p - s)) ^ ((L : ℝ) - 1 / 2) := by
  have ha : 0 < (L : ℝ) - 1 / 2 := by
    have : (1 : ℝ) ≤ L := by exact_mod_cast hL
    linarith
  have he : damp p (phi L s) = (Ioi 0).indicator
      (fun t : ℝ => scale L * (t ^ ((L : ℝ) - 1 / 2 - 1) * Real.exp (-((p - s) * t)))) := by
    funext t
    rcases lt_or_ge 0 t with ht | ht
    · rw [indicator_of_mem (mem_Ioi.mpr ht), damp, phi, ite_eq_left ht, exponent,
        show -((p - s) * t) = -(p * t) + s * t by ring, Real.exp_add]
      ring_nf
    · rw [indicator_of_notMem (show t ∉ Ioi 0 from ht.not_gt), damp, phi, ite_eq_right ht.not_gt,
        mul_zero]
  rw [laplace, he, integral_indicator measurableSet_Ioi, integral_const_mul,
    Real.integral_rpow_mul_exp_neg_mul_Ioi ha (sub_pos.mpr hs), scale]
  have := (Real.Gamma_pos_of_pos ha).ne'
  rw [mul_left_comm, inv_mul_cancel₀ this, mul_one]

theorem laplace_heaviside (hp : 0 < p) : laplace p heaviside = 1 / p := by
  have he : damp p heaviside = (Ioi 0).indicator (fun t : ℝ => Real.exp (-(p * t))) := by
    funext t
    simp [damp, heaviside, step, indicator, mul_ite]
  rw [laplace, he, integral_indicator measurableSet_Ioi]
  simpa using Real.integral_rpow_mul_exp_neg_mul_Ioi zero_lt_one hp

theorem damp_phi_integrable (hL : 1 ≤ L) (hs : s < p) :
    Integrable (damp p (phi L s)) := by
  apply Integrable.of_integral_ne_zero
  change laplace p (phi L s) ≠ 0
  rw [laplace_phi hL hs]
  exact (Real.rpow_pos_of_pos (one_div_pos.mpr (sub_pos.mpr hs)) _).ne'

theorem damp_heaviside_integrable (hp : 0 < p) : Integrable (damp p heaviside) := by
  apply Integrable.of_integral_ne_zero
  change laplace p heaviside ≠ 0
  rw [laplace_heaviside hp]
  positivity

/-- The real Laplace transform of the actual threefold convolution. -/
theorem laplace_g (hL : 1 ≤ L) (hp : 1 < p) :
    Integrable (damp p (g L)) ∧
    laplace p (g L) = 1 / (p * (p ^ 2 - 1) ^ ((L : ℝ) - 1 / 2)) := by
  have hp' : -1 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hh := laplace_convolution (damp_heaviside_integrable hp0) (damp_phi_integrable hL hp')
  have hf := laplace_convolution (damp_phi_integrable hL hp) hh.1
  refine ⟨hf.1, ?_⟩
  rw [g, hf.2, hh.2, laplace_heaviside hp0, laplace_phi hL hp, laplace_phi hL hp',
    show p ^ 2 - 1 = (p - 1) * (p - -1) by ring,
    Real.mul_rpow (sub_nonneg.mpr hp.le) (sub_nonneg.mpr hp'.le)]
  simp only [one_div, Real.inv_rpow (sub_nonneg.mpr hp.le),
    Real.inv_rpow (sub_nonneg.mpr hp'.le), mul_inv]
  ring

end Stacks.Odd

end
