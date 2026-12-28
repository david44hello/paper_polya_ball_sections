-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.EdgeSchwartz
public import Stacks.Core

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real
open scoped RealInnerProductSpace FourierTransform ContDiff

namespace Stacks.FreeWave
variable {d : ℕ} {g : Euc d → ℂ}

open scoped ComplexConjugate
variable {R : ℝ} {f : ℝ → ℝ}

def transform (f : ℝ → ℝ) := 𝓕 (fun x => (f x : ℂ))
def weight (f : ℝ → ℝ) (t : ℝ) := (transform f t).re

theorem time_real (he : Function.Even f) (t : ℝ) :
    transform f t = (weight f t : ℂ) := by
  have h : transform f (-t) = transform f t := by
    rw [transform,← Real.fourierInv_eq_fourier_neg,Real.fourierInv_eq_fourier_comp_neg]
    simp only [he _]
  have hj : conj (transform f t) = transform f t := by
    refine Eq.trans ?_ h
    unfold transform
    rw [Real.fourier_eq',Real.fourier_eq',← integral_conj]
    exact integral_congr_ae (.of_forall fun y => by
      simp [smul_eq_mul,← Complex.exp_conj,map_ofNat])
  apply Complex.ext
  · rfl
  have h₁ := congrArg Complex.im hj
  rw [Complex.conj_im] at h₁
  rw [Complex.ofReal_im]
  linarith

theorem time_data (hf : Edges.Test f R) (hr : Edges.Rapid f) :
    Continuous (weight f) ∧ Integrable (weight f) ∧ ∀ t, R < |t| → weight f t = 0 := by
  obtain ⟨g,hg⟩ := hf.schwartz hr
  have he : transform f = ⇑(𝓕 g : SchwartzMap ℝ ℂ) := by
    rw [SchwartzMap.fourier_coe,show ⇑g = fun x => (f x : ℂ) from funext hg]
    rfl
  refine ⟨?_,?_,fun t ht => ?_⟩
  · unfold weight
    rw [he]
    exact Complex.continuous_re.comp (𝓕 g).continuous
  · unfold weight
    rw [he]
    exact (𝓕 g).integrable.re
  · rw [weight,transform,hf.limited t ht,Complex.zero_re]

theorem reconstruct (hf : Edges.Test f R) (hr : Edges.Rapid f) (s : ℝ) :
    (∫ t, weight f t * Real.cos (2*π*t*s)) = f s := by
  obtain ⟨_,hi,_⟩ := time_data hf hr
  have hc : Continuous (fun x => (f x : ℂ)) := Complex.continuous_ofReal.comp hf.cont
  have h : Integrable (transform f) := by
    rw [show transform f = fun t => (weight f t : ℂ) from funext (time_real hf.even)]
    exact hi.ofReal
  have he : 𝓕⁻ (transform f) s = (f s : ℂ) :=
    congrFun (hc.fourierInv_fourier_eq hf.integrable.ofReal h) _
  rw [Real.fourierInv_eq'] at he
  let G (t : ℝ) := Complex.exp ((2*π*⟪t,s⟫ : ℝ) * Complex.I) • transform f t
  have hg : Integrable G := h.bdd_mul (c := 1) (by fun_prop)
    (.of_forall fun t => by simp [Complex.norm_exp])
  have hz : (∫ t, (G t).re) = f s := by
    have eq : (∫ t, G t) = ↑(f s) := he
    exact (integral_re hg).trans (congrArg Complex.re eq)
  rw [← hz]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only [G,time_real hf.even t,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,Complex.exp_ofReal_mul_I_re,mul_zero,sub_zero,Real.inner_apply]
  rw [mul_comm (weight f t),mul_assoc]

end Stacks.FreeWave
