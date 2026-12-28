-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Stacks.CausalZero
public import Stacks.Fundamental
public import Stacks.LocalOrder
@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff Convolution
namespace Stacks.Local
open Stacks.Causal
variable {R : ℝ} {L : ℕ} {b f g φ : ℝ → ℝ}


theorem op_translate (L : ℕ) (φ : ℝ → ℝ) (y : ℝ) :
    op L (fun x => φ (x+y)) = fun x => op L φ (x+y) := by
  induction L with
  | zero => rfl
  | succ L ih =>
    rw [op,ih,show deriv (fun x => op L φ (x+y)) = fun x => deriv (op L φ) (x+y)
      from funext (deriv_comp_add_const _ _)]
    funext x
    rw [Pi.sub_apply,deriv_comp_add_const,op]
    rfl

theorem swap (f g : ℝ → ℝ) : (f ⋆ g) = (g ⋆ f) := by
  funext x
  rw [convolution_lsmul_swap]
  change (∫ t, f (x-t) * g t) = ∫ t, g t * f (x-t)
  simp_rw [mul_comm (g _)]

theorem translate {p : ℝ} (hf : Integrable (Odd.damp p f)) (hg : Integrable (Odd.damp p g))
    (hc : Continuous φ) (hk : HasCompactSupport φ) :
    (∫ x, (f ⋆ g) x * φ x) = ∫ y, f y * ∫ x, g x * φ (x+y) := by
  rw [Fundamental.convolution_test hf hg hc hk]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [← integral_add_right_eq_self (fun x => g (x-y)*φ x) y]
  simp only [add_sub_cancel_right]

theorem damped_tail : Integrable (Odd.damp 2 Odd.tail) :=
  (Odd.laplace_causal (by norm_num : (1:ℝ)<2)).1

theorem Right.applyJ (h : Right R f) : Right R (Causal.applyJ f) := by
  have h' := h.conv damped_tail Fundamental.tail_nonpos
  change Right R (fun x => f x + (Odd.tail ⋆ f) x)
  rw [swap Odd.tail f]
  refine ⟨?_,?_⟩
  · exact (h.finite.add h'.finite).congr (ae_of_all _ fun x => (mul_add _ _ _).symm)
  · filter_upwards [h.zero,h'.zero] with x hx hx' ht
    rw [hx ht,hx' ht,zero_add]

theorem integral_applyJ (h : Right R b) (hc : Continuous φ) (hk : HasCompactSupport φ) :
    (∫ x, applyJ b x * φ x) =
      (∫ x, b x * φ x) + ∫ y, Odd.tail y * ∫ x, b x * φ (x+y) := by
  have hi := h.conv damped_tail Fundamental.tail_nonpos
  rw [← swap Odd.tail b] at hi
  simp only [Causal.applyJ,add_mul]
  rw [integral_add (pair_int h hc hk) (pair_int hi hc hk),
    translate damped_tail h.finite hc hk]

/-- Transfer the L integrations by parts through the causal convolution,
so the full residual is the L-th derivative of an ordinary function. -/
theorem reduce (hf : Integrable f) (hs : Even.Supported R f) (hw : Sob L f) :
    HasOrder R L (fun φ => ∫ x, applyJ f x * op L φ x) := by
  obtain ⟨b,hb,he⟩ := differential hf hs hw L 0 (by omega)
  simp only [iteratedDeriv_zero] at he
  refine ⟨_,hb.applyJ,fun φ hc hk => ?_⟩
  obtain ⟨ho,ho'⟩ := Fundamental.op_test L hc hk
  obtain ⟨hd,hd'⟩ := deriv_test hc hk L
  dsimp only
  rw [integral_applyJ (of_supported hf hs) ho.continuous ho',
    integral_applyJ hb hd.continuous hd',he φ hc hk]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have hm : ContDiff ℝ ∞ (fun x => φ (x+y)) := hc.comp (contDiff_id.add contDiff_const)
  have hm' : HasCompactSupport (fun x => φ (x+y)) := hk.comp_homeomorph (Homeomorph.addRight y)
  have hh := he _ hm hm'
  rw [op_translate,iteratedDeriv_comp_add_const] at hh
  exact congrArg (Odd.tail y * ·) hh

end Stacks.Local
