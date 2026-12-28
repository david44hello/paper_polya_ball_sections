-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Stacks.Kernel
public import Stacks.CausalCosine
@[expose] public noncomputable section

open MeasureTheory Set Filter Topology Real
open scoped ENNReal RealInnerProductSpace FourierTransform Convolution ContDiff
namespace Stacks.Causal
open Stationary
variable {R t : ℝ} {φ η f : ℝ → ℝ}


theorem exp_cos (ht : 0 < t) (k : ℝ) :
    (∫ x in Ioi (0:ℝ), Real.exp (-t*x) * Real.cos (k*x)) = t / (k^2+t^2) := by
  let z := Even.point (-t) k
  have hz : z.re < 0 := by simpa [z] using ht
  have hi := integrableOn_exp_mul_complex_Ioi hz 0
  have he : (∫ x : ℝ in Ioi 0, (Complex.exp (z*x)).re) =
      (∫ x : ℝ in Ioi 0, Complex.exp (z*x)).re := integral_re hi
  rw [integral_exp_mul_complex_Ioi hz] at he
  simp only [Complex.exp_re,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,z,Even.point_im,Even.point_re,mul_zero,sub_zero,zero_add,
    Complex.ofReal_zero,Complex.exp_zero,Complex.div_re,Complex.normSq_apply,
    Complex.neg_re,Complex.neg_im,Complex.one_re,Complex.one_im,neg_zero,zero_mul,
    zero_div] at he
  simpa [sq,add_comm] using he

theorem poisson (h : Even.Test R φ) (ht : 0 < t) :
    IntegrableOn (fun k => t / (k^2+t^2) * cosineTransform φ k) (Ioi 0) ∧
    (∫ k in Ioi (0:ℝ), t / (k^2+t^2) * cosineTransform φ k) =
      π/2 * ∫ x, Real.exp (-t*|x|) * φ x := by
  let F (x k : ℝ) := (Real.exp (-t*x)*cosineTransform φ k)*Real.cos (k*x)
  have hi : Integrable (Function.uncurry F)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
    have hc : Continuous (fun p : ℝ × ℝ => Real.cos (p.2*p.1)) := by fun_prop
    apply ((integrableOn_exp_mul_Ioi (neg_neg_of_pos ht) 0).mul_prod
      (cosine_integrable h).integrableOn).mul_bdd hc.aestronglyMeasurable (c := 1)
    exact .of_forall fun p => (Real.norm_eq_abs _).trans_le (Real.abs_cos_le_one _)
  have hk (k : ℝ) : (∫ x in Ioi (0:ℝ), F x k) =
      t / (k^2+t^2) * cosineTransform φ k := by
    simp only [F,mul_right_comm _ (cosineTransform φ k), integral_mul_const,exp_cos ht]
  have hx (x : ℝ) : (∫ k in Ioi (0:ℝ), F x k) =
      Real.exp (-t*x) * (π/2*(φ x + φ (-x))) := by
    simp only [F,mul_assoc,integral_const_mul,mul_comm (cosineTransform φ _),
      cosine_inversion h]
  constructor
  · simp_rw [← hk]
    exact hi.integral_prod_right
  let g := fun x => Real.exp (-t*|x|)*φ x
  have hg : Integrable g := by
    apply Continuous.integrable_of_hasCompactSupport
    · have := h.1.continuous; unfold g; fun_prop
    · exact h.compact.mul_left
  simp_rw [← hk]
  rw [← integral_integral_swap hi]
  simp_rw [hx]
  change _ = π/2 * ∫ x, g x
  rw [← half_integral hg,← integral_add hg.integrableOn hg.comp_neg.integrableOn,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hp => ?_
  simp only [g,abs_neg,abs_of_pos hp]
  ring

theorem rational (h : Even.Test R φ) (ht : 0 < t) :
    (∫ k in Ioi (0:ℝ), k^2/(k^2+t^2) * cosineTransform φ k) =
      π * φ 0 - t * (π/2 * ∫ x, Real.exp (-t*|x|)*φ x) := by
  have he := cosine_inversion h 0
  simp only [mul_zero,Real.cos_zero,one_mul,neg_zero] at he
  have hs (k : ℝ) : k^2 / (k^2+t^2) * cosineTransform φ k =
      cosineTransform φ k - t * (t / (k^2+t^2) * cosineTransform φ k) := by
    have : 0 < k^2+t^2 := by positivity
    field_simp
    ring
  obtain ⟨hi,hp⟩ := poisson h ht
  simp_rw [hs]
  rw [integral_sub (cosine_integrable h).integrableOn (hi.const_mul t),
    integral_const_mul,hp,he]
  ring

end Stacks.Causal
