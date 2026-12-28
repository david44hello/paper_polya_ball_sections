-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.EdgeDecay

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open scoped FourierTransform RealInnerProductSpace

namespace Stacks.Edges
open Real

def Limited (f : ℝ → ℝ) (R : ℝ) :=
  ∀ t : ℝ, R < |t| → 𝓕 (fun x => (f x : ℂ)) t = 0

namespace Limited
variable {f g : ℝ → ℝ} {R : ℝ}

private theorem factor (c : ℂ) (h : ℝ → ℂ) (t : ℝ) :
    𝓕 (fun x => c * h x) t = c * 𝓕 h t := by
  simp only [Real.fourier_eq',smul_eq_mul]
  rw [← integral_const_mul]
  exact integral_congr_ae (.of_forall fun x => mul_left_comm _ _ _)

theorem const_mul (hf : Limited f R) (a : ℝ) : Limited (fun x => a * f x) R := by
  intro t ht
  simp only [Complex.ofReal_mul]
  rw [factor (a : ℂ) (fun x => (f x : ℂ)),hf t ht,mul_zero]

theorem add (hf : Limited f R) (hg : Limited g R) (hi : Integrable f) (hj : Integrable g) :
    Limited (fun x => f x + g x) R := by
  intro t ht
  simp only [Complex.ofReal_add,Real.fourier_eq,smul_add]
  rw [integral_add ((Real.fourierIntegral_convergent_iff t).mpr hi.ofReal)
    ((Real.fourierIntegral_convergent_iff t).mpr hj.ofReal)]
  exact (congrArg₂ (· + ·) (hf t ht) (hg t ht)).trans (add_zero _)

theorem translate (hf : Limited f R) (a : ℝ) : Limited (fun x => f (x-a)) R := by
  intro t ht
  have he := congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar
    volume (innerₗ ℝ) (fun x => (f x : ℂ)) (-a)) t
  simp only [sub_eq_add_neg]
  exact he.trans (by change _ • 𝓕 (fun x => (f x : ℂ)) t = 0; rw [hf t ht,smul_zero])

theorem dilation (hf : Limited f R) {b : ℝ} (hb : b ≠ 0) :
    Limited (fun x => f (b*x)) (R * |b|) := by
  intro t ht
  have h := hf (t/b) (by rw [abs_div]; exact (lt_div_iff₀ (abs_pos.mpr hb)).mpr ht)
  rw [Real.fourier_real_eq] at h ⊢
  have he := Measure.integral_comp_mul_left
    (fun v : ℝ => Real.fourierChar (-(v*(t/b))) • (f v : ℂ)) b
  simp only [show ∀ x : ℝ, b*x*(t/b) = x*t by intro x;field_simp,h,smul_zero] at he
  exact he

theorem weight (hf : Limited f R) (hi : Integrable f)
    (hj : Integrable (fun x => x * f x)) : Limited (fun x => x * f x) R := by
  intro t ht
  let F := fun x => (f x : ℂ)
  have hs : 𝓕 F =ᶠ[𝓝 t] fun _ => 0 :=
    (continuous_abs.continuousAt.eventually (lt_mem_nhds ht)).mono fun x hx => hf x hx
  have hzero := hs.deriv_eq
  have hm : Integrable (fun x => x • F x) := by
    simpa only [F,Complex.real_smul,Complex.ofReal_mul] using (show Integrable (fun x => ((x * f x : ℝ) : ℂ)) from hj.ofReal)
  rw [Real.deriv_fourier hi.ofReal hm,deriv_const] at hzero
  let c : ℂ := -2 * π * Complex.I
  have hc : c ≠ 0 := by simp [c,Complex.I_ne_zero,Real.pi_ne_zero]
  apply (mul_eq_zero.mp (show c * 𝓕 (fun x => ((x * f x : ℝ) : ℂ)) t = 0 from ?_)).resolve_left hc
  rw [← factor]
  simpa only [F,c,smul_eq_mul,Complex.ofReal_mul,mul_assoc] using hzero

theorem integrate (hg : Limited g R) (hR : 0 ≤ R) (hi : Integrable f)
    (hj : Integrable g) (hd : ∀ x, HasDerivAt f (g x) x) : Limited f R := by
  intro t ht
  let F := fun x => (f x : ℂ)
  have he : deriv F = fun x => (g x : ℂ) := funext fun x => (hd x).ofReal_comp.deriv
  have h := congrFun (Real.fourier_deriv hi.ofReal
    (fun x => (hd x).ofReal_comp.differentiableAt) (by rw [he]; exact hj.ofReal)) t
  rw [he,hg t ht,smul_eq_mul] at h
  have hn : t ≠ 0 := abs_pos.mp (hR.trans_lt ht)
  exact (mul_eq_zero.mp h.symm).resolve_left (by simp [hn,Real.pi_ne_zero,Complex.I_ne_zero])

end Limited

namespace Band
variable (B : Band)

theorem guard_integrable : Integrable B.K.guard := by
  have he : B.major 0 = B.K.guard := funext fun s => by simp [major]
  exact he ▸ B.major_integrable 0

theorem guard_limited : Limited B.K.guard B.R := by
  let c := -B.K.mean⁻¹
  have hf : Limited B.K.ρ B.R := B.outside
  apply ((hf.weight B.K.integrable B.K.weighted).const_mul c).integrate B.pos.le
    B.guard_integrable (B.K.weighted.const_mul c)
  intro x
  convert B.guard_deriv x using 1
  unfold c
  ring

end Band
end Stacks.Edges
