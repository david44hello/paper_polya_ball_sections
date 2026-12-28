-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.FreeInput

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real
open scoped RealInnerProductSpace FourierTransform ContDiff

namespace Stacks.FreeWave
variable {d : ℕ} {g : Euc d → ℂ}

theorem phase_translation (u : Euc d → ℝ) (hu : Integrable u) (x ξ : Euc d) :
    (phase x ξ * start u ξ).re =
      ∫ y, u y * Real.cos (2*π*⟪ξ,x-y⟫) := by
  let F := fun y => phase (x-y) ξ * (u y : ℂ)
  have hi : Integrable F :=
    (show Integrable (fun y => (u y : ℂ)) from hu.ofReal).bdd_mul
      (c := 1) (by unfold phase;fun_prop) (.of_forall fun _ => (phase_unit _ _).le)
  have he : phase x ξ * start u ξ = ∫ y, F y := by
    rw [start,Real.fourier_eq',← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only [phase,F,toC,smul_eq_mul,← mul_assoc,← Complex.exp_add,inner_sub_right]
    rw [real_inner_comm ξ y]
    push_cast
    ring_nf
  rw [he,← show (∫ y, (F y).re) = (∫ y, F y).re from integral_re hi]
  exact integral_congr_ae (.of_forall fun y => by
    simp only [F,phase,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,
      Complex.exp_ofReal_mul_I_re,mul_zero,sub_zero];exact mul_comm _ _)

end Stacks.FreeWave
