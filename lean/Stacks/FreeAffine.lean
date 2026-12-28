-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.FreeInput

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real
open scoped RealInnerProductSpace FourierTransform ContDiff

namespace Stacks.FreeWave
variable {d : ℕ} {g : Euc d → ℂ}

theorem move (u : Euc d → ℝ) (a : Euc d) (t : ℝ) (x : Euc d) :
    wave (start (fun y => u (y+a))) t x = wave (start u) t (x+a) := by
  have h (ξ : Euc d) : start (fun y => u (y+a)) ξ =
      Real.fourierChar ⟪ξ,a⟫ • start u ξ := by
    rw [real_inner_comm]
    exact congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar volume
      (innerₗ (Euc d)) (toC u) a) ξ
  simp only [wave,value,Real.fourierInv_eq]
  congr 1
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  simp only [times,h,inner_add_right,AddChar.map_add_eq_mul,Circle.smul_def,
    Circle.coe_mul,smul_eq_mul]
  ring

theorem turn (u : Euc d → ℝ) (A : Euc d ≃ₗᵢ[ℝ] Euc d) (t : ℝ) (x : Euc d) :
    wave (start (u ∘ A)) t x = wave (start u) t (A x) := by
  have he : times (cosine t) (start (u ∘ A)) = times (cosine t) (start u) ∘ A := by
    funext ξ
    rw [times,Function.comp_apply,times,show start (u ∘ A) ξ = start u (A ξ)
      from Real.fourier_comp_linearIsometry A (toC u) ξ,cosine,cosine,freq,freq,A.norm_map]
  rw [wave,value,he,Real.fourierInv_comp_linearIsometry]
  rfl

theorem odd (u : Euc d → ℝ) (A : Euc d ≃ₗᵢ[ℝ] Euc d) (a : Euc d) (t : ℝ)
    (hu : ∀ y, u (A y + a) = -u y) (x : Euc d) (hx : A x + a = x) :
    wave (start u) t x = 0 := by
  have ho : (fun y => u (y+a)) ∘ A = fun y => -u y := funext hu
  have h := turn (fun y => u (y+a)) A t x
  rw [move,hx,ho] at h
  have hm (ξ : Euc d) : start (fun y => -u y) ξ = -start u ξ := by
    simp [start,Real.fourier_eq',toC,integral_neg]
  have hz : wave (start (fun y => -u y)) t x = -wave (start u) t x := by
    simp only [wave,value,inverse,times,hm,mul_neg,integral_neg,Complex.neg_re]
  linarith

end Stacks.FreeWave
