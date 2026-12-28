-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.MicroMeasured

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Metric
open scoped ContDiff RealInnerProductSpace FourierTransform
namespace Stacks.Micro
variable {d : ℕ} {ψ : ℝ → ℝ} {A C δ l τ : ℝ}

def timeFT (ψ : ℝ → ℝ) (s : ℝ) :=
  ∫ t : ℝ, Complex.exp ((-(s*t):ℝ) * Complex.I) * (ψ t : ℂ)

def toneFT (ψ : ℝ → ℝ) (A l τ : ℝ) :=
  ∫ t : ℝ, Complex.exp ((-(A*τ*t):ℝ) * Complex.I) * (ψ t : ℂ) * (Real.cos (l*t):ℂ)

theorem timeFT_eq (ψ : ℝ → ℝ) (s : ℝ) :
    timeFT ψ s = 𝓕 (fun t => (ψ t:ℂ)) (s/(2*π)) := by
  rw [timeFT,Real.fourier_eq']
  apply integral_congr_ae
  refine .of_forall fun t => ?_
  dsimp only
  rw [Real.inner_apply,smul_eq_mul]
  have he : -2 * π * (t * (s / (2 * π))) = -(s*t) := by field_simp
  rw [he]

theorem toneFT_eq (h : Weight ψ) (A l τ : ℝ) :
    toneFT ψ A l τ = (timeFT ψ (A*τ-l) + timeFT ψ (A*τ+l))/2 := by
  have hi (s : ℝ) : Integrable (fun t : ℝ =>
      Complex.exp ((-(s*t):ℝ) * Complex.I) * (ψ t : ℂ)) :=
    (h.1.continuous.integrable_of_hasCompactSupport h.2.1).ofReal.bdd_mul (c := 1)
      (by fun_prop) (.of_forall fun _ => (Complex.norm_exp_ofReal_mul_I _).le)
  rw [toneFT,timeFT,timeFT,← integral_add (hi _) (hi _),← integral_div]
  refine integral_congr_ae (.of_forall fun t => ?_)
  have hp : (↑(-((A*τ-l)*t)) : ℂ) * Complex.I =
      ↑(-(A*τ*t)) * Complex.I + ↑(l*t) * Complex.I := by push_cast; ring
  have hm : (↑(-((A*τ+l)*t)) : ℂ) * Complex.I =
      ↑(-(A*τ*t)) * Complex.I + -(↑(l*t) * Complex.I) := by push_cast; ring
  dsimp only
  rw [Complex.ofReal_cos,Complex.cos,hp,hm,Complex.exp_add,Complex.exp_add]
  ring

theorem timeFT_decay (h : Weight ψ) :
    ∃ B : ℝ, 0 < B ∧ ∀ s, s^2 * ‖timeFT ψ s‖ ≤ B := by
  let p := fun t => (ψ t : ℂ)
  have hs : HasCompactSupport p := h.2.1.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  have hp : ContDiff ℝ ∞ p := Complex.ofRealCLM.contDiff.comp h.1
  let g := 𝓕 (hs.toSchwartzMap hp)
  have hg (x) := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ)
    (m := (2,0)) (k := 2) (n := 0) le_rfl le_rfl g x
  simp only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at hg
  obtain ⟨C,hC⟩ : ∃ C : ℝ, ∀ x : ℝ, (1+|x|)^2 * ‖g x‖ ≤ C := ⟨_,hg⟩
  refine ⟨(2*π)^2 * (|C|+1),by positivity,fun s => ?_⟩
  rw [timeFT_eq]
  change s^2 * ‖𝓕 (⇑(hs.toSchwartzMap hp)) (s/(2*π))‖ ≤ _
  rw [← SchwartzMap.fourier_coe (hs.toSchwartzMap hp)]
  let x := s/(2*π)
  have he : s^2 = (2*π)^2 * x^2 := by unfold x; field_simp
  rw [he,mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ ((hC x).trans (by linarith [le_abs_self C])))
    (by positivity : 0 ≤ (2*π)^2)
  exact mul_le_mul_of_nonneg_right (by nlinarith [abs_nonneg x,sq_abs x]) (norm_nonneg _)

end Stacks.Micro
