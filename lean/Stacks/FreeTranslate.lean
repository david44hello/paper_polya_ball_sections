-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.Core
public import Drum.Analysis

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real
open scoped RealInnerProductSpace FourierTransform ContDiff

namespace Stacks.FreeWave
variable {d : ℕ} {g : Euc d → ℂ}

def phase (x ξ : Euc d) := Complex.exp ((2*π*⟪ξ,x⟫ : ℝ) * Complex.I)

theorem phase_unit (x ξ : Euc d) : ‖phase x ξ‖ = 1 := by
  simp [phase,Complex.norm_exp]

theorem integrable (hg : Integrable g) (x : Euc d) :
    Integrable (fun ξ => phase x ξ * g ξ) :=
  hg.bdd_mul (c := 1) (by unfold phase;fun_prop) (.of_forall fun ξ => (phase_unit _ _).le)

theorem inverse (g : Euc d → ℂ) (x : Euc d) :
    𝓕⁻ g x = ∫ ξ, phase x ξ * g ξ := by
  rw [Real.fourierInv_eq']
  rfl

def shift (i : Fin d) (h : ℝ) : Euc d := EuclideanSpace.single i h

theorem component (i : Fin d) (h : ℝ) (ξ : Euc d) :
    ⟪ξ,shift i h⟫ = h * ξ i := by
  rw [real_inner_comm,shift,EuclideanSpace.inner_single_left]
  rfl

theorem shift_norm (i : Fin d) (h : ℝ) : ‖shift i h‖ = |h| := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _),← real_inner_self_eq_norm_sq,component]
  simp [shift,sq]

theorem phase_cos (x ξ : Euc d) (i : Fin d) (h : ℝ) :
    phase (x + shift i h) ξ + phase (x - shift i h) ξ =
      2 * phase x ξ * (Real.cos (2*π*h*ξ i) : ℂ) := by
  unfold phase
  rw [inner_add_right,inner_sub_right,component,mul_add,mul_sub,← mul_assoc _ h,
    Complex.ofReal_cos,Complex.cos,Complex.ofReal_add,Complex.ofReal_sub,add_mul,sub_mul,
    Complex.exp_add,sub_eq_add_neg,Complex.exp_add]
  ring

theorem two_shifts (hg : Integrable g) (x : Euc d) (i : Fin d) (h : ℝ) :
    (∫ ξ, phase x ξ * ((Real.cos (2*π*h*ξ i) : ℂ) * g ξ)) =
    (𝓕⁻ g (x+shift i h) + 𝓕⁻ g (x-shift i h)) / 2 := by
  rw [inverse,inverse,← integral_add (integrable hg _) (integrable hg _),← integral_div]
  apply integral_congr_ae
  refine .of_forall fun ξ => ?_
  dsimp only
  rw [← add_mul,phase_cos]
  ring

end Stacks.FreeWave
