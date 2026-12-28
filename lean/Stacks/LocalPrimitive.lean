-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Stacks.CausalZero
public import Stacks.Fundamental

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff Convolution
namespace Stacks.Local
open Stacks.Causal
variable {R : ℝ} {L : ℕ} {b f g φ : ℝ → ℝ}


/-- Exponential damping controls the growing primitives at infinity.
All supports in this argument are bounded on the left. -/
structure Right (R : ℝ) (f : ℝ → ℝ) : Prop where
  finite : Integrable (Odd.damp 2 f)
  zero : ∀ᵐ x, x < -R → f x = 0

theorem Right.loc (h : Right R f) : LocallyIntegrable f :=
  Fundamental.locallyIntegrable_of_damp h.finite

theorem Right.conv (h : Right R f) (hg : Integrable (Odd.damp 2 g))
    (hz : ∀ x ≤ 0, g x = 0) : Right R (f ⋆ g) := by
  refine ⟨(Odd.laplace_convolution h.finite hg).1,ae_of_all _ fun x hx => ?_⟩
  change (∫ y, f y * g (x-y)) = 0
  apply integral_eq_zero_of_ae
  filter_upwards [h.zero] with y hy
  change f y * g (x-y) = 0
  rcases lt_or_ge y (-R) with hn|hn
  · rw [hy hn,zero_mul]
  · rw [hz _ (sub_nonpos.mpr (hx.le.trans hn)),mul_zero]

theorem Right.smul (h : Right R f) (s : ℝ) : Right R (fun x => s * f x) := by
  refine ⟨?_,h.zero.mono fun x hx hy => by rw [hx hy,mul_zero]⟩
  exact (h.finite.const_mul s).congr (ae_of_all _ fun x => mul_left_comm s _ _)

theorem Right.sub (h : Right R f) (h' : Right R g) : Right R (f-g) := by
  refine ⟨?_,?_⟩
  · exact (h.finite.sub h'.finite).congr (ae_of_all _ fun x => (mul_sub _ _ _).symm)
  · filter_upwards [h.zero,h'.zero] with x h₁ h₂ hx
    rw [Pi.sub_apply,h₁ hx,h₂ hx,sub_self]

theorem of_supported (hi : Integrable f) (hs : Even.Supported R f) : Right R f := by
  refine ⟨?_,hs.mono fun _ h hx => h fun h' => hx.not_ge h'.1⟩
  have hc : Continuous (fun x : ℝ => Real.exp (-(2*x))) := by fun_prop
  refine (hi.norm.const_mul (Real.exp (2*R))).mono'
    (hc.aestronglyMeasurable.mul hi.aestronglyMeasurable) ?_
  filter_upwards [hs] with x hx
  rw [Odd.damp,norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le]
  by_cases he : x ∈ Icc (-R) R
  · exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [he.1])) (norm_nonneg _)
  · simp [hx he]

theorem deriv_test (hc : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) (j : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv j φ) ∧ HasCompactSupport (iteratedDeriv j φ) := by
  induction j with
  | zero => simpa using And.intro hc hk
  | succ j ih =>
    rw [iteratedDeriv_succ]
    exact ⟨(contDiff_infty_iff_deriv.mp ih.1).2,ih.2.deriv⟩

theorem primitive (hb : Right R b) (hc : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    (∫ x, (b ⋆ Odd.heaviside) x * deriv φ x) = -∫ y, b y * φ y := by
  have hd := (contDiff_infty_iff_deriv.mp hc).2.continuous
  rw [Fundamental.convolution_test hb.finite (Odd.damp_heaviside_integrable (by norm_num))
    hd hk.deriv, ← integral_neg]
  apply integral_congr_ae
  refine ae_of_all _ fun y => ?_
  have hh : (fun x => Odd.heaviside (x-y) * deriv φ x) = (Ioi y).indicator (deriv φ) := by
    funext x
    simp [Odd.heaviside,Odd.step,sub_pos,indicator,ite_mul]
  dsimp only
  rw [hh,integral_indicator measurableSet_Ioi,
    hk.integral_Ioi_deriv_eq (hc.of_le (by simp)),mul_neg]

def HasOrder (R : ℝ) (j : ℕ) (T : (ℝ → ℝ) → ℝ) : Prop :=
  ∃ b, Right R b ∧ ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    T φ = ∫ x, b x * iteratedDeriv j φ x

theorem HasOrder.raise {j : ℕ} {T : (ℝ → ℝ) → ℝ} (h : HasOrder R j T) :
    HasOrder R (j+1) T := by
  obtain ⟨b,hb,he⟩ := h
  have hh := hb.conv (Odd.damp_heaviside_integrable (by norm_num))
    (fun x hx => by simp [Odd.heaviside,Odd.step,hx.not_gt])
  refine ⟨_,hh.smul (-1),fun φ hc hk => ?_⟩
  obtain ⟨hc',hk'⟩ := deriv_test hc hk j
  simp only [iteratedDeriv_succ,he φ hc hk,neg_mul,one_mul,integral_neg,
    primitive hb hc' hk',neg_neg]

theorem HasOrder.mono {j : ℕ} {T : (ℝ → ℝ) → ℝ} (h : HasOrder R j T)
    (hle : j ≤ L) : HasOrder R L T := by
  induction hle with
  | refl => exact h
  | step _ ih => exact ih.raise

end Stacks.Local
