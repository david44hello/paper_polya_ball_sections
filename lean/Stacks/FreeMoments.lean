-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.FreeSpeed

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real
open scoped RealInnerProductSpace FourierTransform ContDiff

namespace Stacks.FreeWave
variable {d : ℕ} {g : Euc d → ℂ}

structure Moments (g : Euc d → ℂ) : Prop where
  cont : Continuous g
  all : ∀ n : ℕ, Integrable (fun ξ => ‖ξ‖^n * ‖g ξ‖)

def value (g : Euc d → ℂ) (x : Euc d) := (𝓕⁻ g x).re
def symbol (i : Fin d) (ξ : Euc d) := ((2*π*ξ i : ℝ) : ℂ) * Complex.I
def diff (i : Fin d) (g : Euc d → ℂ) (ξ : Euc d) := symbol i ξ * g ξ

theorem symbol_bound (i : Fin d) (ξ : Euc d) : ‖symbol i ξ‖ ≤ (2*π) * ‖ξ‖ := by
  rw [symbol,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul,
    abs_of_pos (by positivity : 0 < 2*π)]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le ξ i) (by positivity)

namespace Moments
variable (hg : Moments g)
include hg

theorem int : Integrable g := by
  apply (integrable_norm_iff hg.cont.aestronglyMeasurable).mp
  simpa using hg.all 0

theorem reflect : Moments (fun ξ => g (-ξ)) :=
  ⟨hg.cont.comp continuous_neg,fun n => by simpa using (hg.all n).comp_neg⟩

theorem smooth : ContDiff ℝ ∞ (𝓕⁻ g) := by
  rw [Real.fourierInv_eq_fourier_comp_neg]
  exact Real.contDiff_fourier (N := ⊤) fun n _ => hg.reflect.all n

theorem differentiate (i : Fin d) : Moments (diff i g) := by
  have hc : Continuous (diff i g) := by have := hg.cont; unfold diff symbol; fun_prop
  refine ⟨hc,fun n => ?_⟩
  apply ((hg.all (n+1)).const_mul (2*π)).mono' (by fun_prop)
  refine .of_forall fun ξ => ?_
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖ξ‖^n * ‖diff i g ξ‖),diff,norm_mul,pow_succ]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (symbol_bound i ξ)
    (norm_nonneg _)) (by positivity : 0 ≤ ‖ξ‖^n)).trans_eq ?_
  ring

theorem directional (i : Fin d) (x : Euc d) :
    fderiv ℝ (𝓕⁻ g) x (EuclideanSpace.single i 1) = 𝓕⁻ (diff i g) x := by
  let L : Euc d →L[ℝ] Euc d →L[ℝ] ℝ := innerSL ℝ
  have h₁ : Integrable (fun ξ => ‖ξ‖ * ‖g (-ξ)‖) := by simpa only [pow_one] using hg.reflect.all 1
  have h₂ : Integrable (VectorFourier.fourierSMulRight L (fun ξ => g (-ξ))) := by
    refine (h₁.const_mul (2*π*‖L‖)).mono' hg.reflect.int.1.fourierSMulRight
      (.of_forall fun ξ => ?_)
    rw [← mul_assoc]
    exact VectorFourier.norm_fourierSMulRight_le _ _ _
  rw [Real.fourierInv_eq_fourier_comp_neg,Real.fourierInv_eq_fourier_comp_neg,
    Real.fderiv_fourier hg.reflect.int h₁]
  change 𝓕 (VectorFourier.fourierSMulRight L (fun ξ => g (-ξ))) x _ = _
  rw [Real.fourier_continuousLinearMap_apply h₂]
  refine Real.fourier_congr_ae (.of_forall fun ξ => ?_) x
  have hc : L ξ (EuclideanSpace.single i 1) = ξ i :=
    (EuclideanSpace.inner_single_right i (1 : ℝ) ξ).trans (by simp)
  simp only [VectorFourier.fourierSMulRight_apply,hc,Complex.real_smul,smul_eq_mul,diff,symbol,
    PiLp.neg_apply]
  push_cast
  ring

theorem pd_eq (i : Fin d) : pd i (value g) = value (diff i g) := by
  funext x
  have hd := (hg.smooth.differentiable (by simp) x).hasFDerivAt
  change fderiv ℝ (Complex.reCLM ∘ 𝓕⁻ g) x (EuclideanSpace.single i 1) = _
  rw [(Complex.reCLM.hasFDerivAt.comp x hd).fderiv,ContinuousLinearMap.comp_apply,
    hg.directional]
  rfl

end Moments

theorem schwartz_moments (G : SchwartzMap (Euc d) ℂ) : Moments G :=
  ⟨G.continuous,fun n => G.integrable_pow_mul volume n⟩

end Stacks.FreeWave
