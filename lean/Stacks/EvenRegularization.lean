-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.EvenBoundary

@[expose] public section

noncomputable section

namespace Stacks.Even

open MeasureTheory Set Filter Polynomial
open scoped Topology Real ContDiff

/-! ### Moving the regularised Hilbert kernel across the pairing -/

/-- The factor 1/π is applied outside the integral. -/
def oddKernel (ε u : ℝ) : ℝ := u / (u ^ 2 + ε ^ 2)

/-- On inputs supported in the closed interval the integral may be taken over its interior. -/
def regularized (R : ℝ) (b : ℝ → ℝ) (ε x : ℝ) : ℝ :=
  1 / π * ∫ s in Ioo (-R) R, oddKernel ε (x - s) * b s

def pairingIntegrand (R : ℝ) (b : ℝ → ℝ) (j : ℕ) (ε x s : ℝ) : ℝ :=
  (x ^ j * arcsine R x * b s) * oddKernel ε (x - s)

variable {R ε : ℝ} {b : ℝ → ℝ}

theorem oddKernel_bound (hε : 0 < ε) (u : ℝ) : ‖oddKernel ε u‖ ≤ 1 / ε := by
  rw [oddKernel, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < u ^ 2 + ε ^ 2),
    div_le_div_iff₀ (by positivity) hε]
  nlinarith [sq_nonneg (|u| - ε), sq_abs u]

theorem pairing_integrable (hR : 0 < R) (hb : IntegrableOn b (Ioo (-R) R))
    (hε : 0 < ε) (j : ℕ) :
    Integrable (Function.uncurry (pairingIntegrand R b j ε))
      ((volume.restrict (Ioo (-R) R)).prod (volume.restrict (Ioo (-R) R))) := by
  have hc : Continuous (fun p : ℝ × ℝ => oddKernel ε (p.1 - p.2)) := by
    unfold oddKernel
    exact Continuous.div (by fun_prop) (by fun_prop) (fun _ => by positivity)
  exact ((integrable_moment (arcsine_integrable hR) j).mul_prod hb).mul_bdd
    hc.aestronglyMeasurable (.of_forall fun _ => oddKernel_bound hε _)

/-- The minus sign comes from the real part of 1/(s+iε−x). -/
theorem pairing_inner (hR : 0 < R) (hε : 0 < ε) (b : ℝ → ℝ) (j : ℕ) (s : ℝ) :
    (∫ x in Ioo (-R) R, pairingIntegrand R b j ε x s) =
      -(weightedTransform R j (point s ε)).re * b s := by
  have hi := weighted_integrable hR (show 0 < (point s ε).im by simpa using hε) j
  have he : (weightedTransform R j (point s ε)).re =
      ∫ x in Ioo (-R) R, ((x : ℂ) ^ j * kernel R (point s ε) 1 x).re :=
    (integral_re hi).symm
  rw [he, ← integral_neg, ← integral_mul_const]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x _
  dsimp only
  rw [pairingIntegrand, oddKernel, kernel, ← Complex.ofReal_pow,
    Complex.mul_re, Complex.div_re, Complex.normSq_apply]
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_one, one_mul,
    Complex.sub_re, Complex.sub_im, point_re, point_im, sub_zero, zero_mul,
    zero_div, add_zero]
  rw [show s - x = -(x - s) by ring]
  simp only [← sq]
  ring

theorem pairing_fubini (hR : 0 < R) (hb : IntegrableOn b (Ioo (-R) R))
    (hε : 0 < ε) (j : ℕ) :
    moment (-R) R (fun x => regularized R b ε x * arcsine R x) j =
      1 / π * ∫ s in Ioo (-R) R, ∫ x in Ioo (-R) R, pairingIntegrand R b j ε x s := by
  rw [← integral_integral_swap (pairing_integrable hR hb hε j), ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x _
  dsimp only [regularized]
  have he (s : ℝ) : pairingIntegrand R b j ε x s =
      x ^ j * arcsine R x * (oddKernel ε (x - s) * b s) := by
    unfold pairingIntegrand
    ring
  simp only [he, integral_const_mul]
  ring

/-- The right side converges by dominated convergence. In particular, singular
endpoint values of the weight are handled by an L¹ majorant, not by pointwise
boundedness on the closed interval. -/
theorem pairing_tendsto (hR : 0 < R) (hb : IntegrableOn b (Ioo (-R) R))
    (hw : IntegrableOn (fun s => b s * arcsine R s) (Ioo (-R) R)) (j : ℕ) :
    Tendsto (fun ε => moment (-R) R (fun x => regularized R b ε x * arcsine R x) j)
      (𝓝[>] 0) (𝓝 (-(∫ s in Ioo (-R) R, (Q R j).eval s * b s))) := by
  obtain ⟨C, hC, hbound⟩ := weighted_bound hR j
  let G (e s : ℝ) := ∫ x in Ioo (-R) R, pairingIntegrand R b j e x s
  let B (s : ℝ) := C * (‖b s‖ + ‖b s * arcsine R s‖)
  have hi : IntegrableOn B (Ioo (-R) R) := (hb.norm.add hw.norm).const_mul C
  have ht : Tendsto (fun e => ∫ s in Ioo (-R) R, G e s) (𝓝[>] 0)
      (𝓝 (∫ s in Ioo (-R) R, -(π * (Q R j).eval s) * b s)) := by
    apply tendsto_integral_filter_of_dominated_convergence B _ _ hi
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      refine ((weighted_re_tendsto hR hs j).neg.mul_const (b s)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with e he
      exact (pairing_inner hR he b j s).symm
    · filter_upwards [self_mem_nhdsWithin] with e he
      exact (pairing_integrable hR hb he j).integral_prod_right.aestronglyMeasurable
    · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with e he
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      dsimp only [G, B]
      rw [pairing_inner hR he.1, norm_mul, norm_neg, Real.norm_eq_abs]
      refine ((mul_le_mul_of_nonneg_right
        ((Complex.abs_re_le_norm _).trans (hbound s hs e he)) (norm_nonneg (b s)))).trans ?_
      rw [norm_mul, Real.norm_eq_abs (arcsine R s), abs_of_pos (arcsine_pos hs)]
      exact le_of_eq (by ring)
  have ht' := ht.const_mul (1 / π)
  have heq : (1 / π) * (∫ s in Ioo (-R) R, -(π * (Q R j).eval s) * b s) =
      -(∫ s in Ioo (-R) R, (Q R j).eval s * b s) := by
    rw [← integral_const_mul, ← integral_neg]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro s _
    dsimp only
    have := Real.pi_ne_zero
    field_simp
  rw [heq] at ht'
  refine ht'.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with e he
  exact (pairing_fubini hR hb he j).symm

end Stacks.Even
end
