-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Stacks.Kernel
public import Stacks.CausalResolvent
@[expose] public noncomputable section

open MeasureTheory Set Filter Topology Real
open scoped ENNReal RealInnerProductSpace FourierTransform Convolution ContDiff
namespace Stacks.Causal
open Stationary
variable {R t : ℝ} {φ η f : ℝ → ℝ}


def arcs (t : ℝ) := 1 / √(1-t^2)

theorem arcs_int : IntegrableOn arcs (Ioo 0 1) ∧
    2/π * (∫ t in Ioo (0:ℝ) 1, arcs t) = 1 := by
  have he : Odd.denominator 1 1 = fun _ => 1 := by
    funext x; unfold Odd.denominator; ring
  have h := Odd.rational_arcsine one_pos one_pos
  rw [he] at h
  unfold arcs
  simpa using h

def rationalPart (φ : ℝ → ℝ) (k t : ℝ) :=
  arcs t * (k^2 / (k^2+t^2) * cosineTransform φ k)

theorem rational_integrable (h : Even.Test R φ) :
    Integrable (Function.uncurry (rationalPart φ))
      ((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioo (0:ℝ) 1))) := by
  let g := fun p : ℝ × ℝ => p.1^2 / (p.1^2+p.2^2)
  have hm : Measurable g := by unfold g; fun_prop
  have hn (p : ℝ × ℝ) : ‖g p‖ ≤ 1 := by
    unfold g
    rw [Real.norm_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ (by linarith [sq_nonneg p.2]) (by positivity)
  have hi := ((cosine_integrable h).integrableOn (s := Ioi 0) |>.mul_prod
    arcs_int.1).mul_bdd hm.aestronglyMeasurable (c := 1) (ae_of_all _ hn)
  apply hi.congr
  refine ae_of_all _ fun p => ?_
  dsimp only [rationalPart,g,Function.uncurry]
  ring

def high (φ : ℝ → ℝ) :=
  ∫ k in Ioi (0:ℝ), k * (1 + k^2)^(-(1:ℝ)/2) * cosineTransform φ k

def correction (φ : ℝ → ℝ) (t : ℝ) :=
  t * arcs t * ∫ x, Real.exp (-t*|x|) * φ x

theorem integrated_rational (h : Even.Test R φ) (ht : 0 < t) :
    2/π * (∫ k in Ioi (0:ℝ), rationalPart φ k t) =
      2*arcs t*φ 0 - correction φ t := by
  simp only [rationalPart,integral_const_mul,rational h ht,correction]
  field_simp

theorem high_eq (h : Even.Test R φ) :
    high φ = π * φ 0 - ∫ t in Ioo (0:ℝ) 1, correction φ t := by
  have hi := rational_integrable h
  have hh (k : ℝ) (hk : k ∈ Ioi (0:ℝ)) :
      k * (1+k^2)^(-(1:ℝ)/2) * cosineTransform φ k =
        2/π * ∫ t in Ioo (0:ℝ) 1, rationalPart φ k t := by
    rw [neg_div,Real.rpow_neg (by positivity),← Real.sqrt_eq_rpow,← div_eq_mul_inv,
      Odd.frequency_identity hk,mul_assoc,← integral_mul_const]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    unfold rationalPart arcs
    ring
  unfold high
  rw [setIntegral_congr_fun measurableSet_Ioi hh,integral_const_mul,integral_integral_swap hi,
    ← integral_const_mul]
  have hi' : IntegrableOn (fun t => 2/π * ∫ k in Ioi (0:ℝ), rationalPart φ k t)
      (Ioo 0 1) := hi.integral_prod_right.const_mul (2/π)
  have hg := (arcs_int.1.const_mul 2).mul_const (φ 0)
  have he : (fun t => correction φ t) =ᵐ[volume.restrict (Ioo (0:ℝ) 1)]
      fun t => 2*arcs t*φ 0 - 2/π * ∫ k in Ioi (0:ℝ), rationalPart φ k t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [integrated_rational h ht.1,sub_sub_cancel]
  rw [integral_congr_ae he,integral_sub hg hi',integral_mul_const,integral_const_mul]
  have hs : 2 * (∫ t in Ioo (0:ℝ) 1, arcs t) = π := by
    have hh' := arcs_int.2
    field_simp at hh'
    linarith
  rw [integral_const_mul,hs]
  simp

end Stacks.Causal
