-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Stacks.CausalZero
public import Stacks.Fundamental
public import Stacks.LocalTest
@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff Convolution
namespace Stacks.Local
open Stacks.Causal
variable {R : ℝ} {L : ℕ} {b f g φ : ℝ → ℝ}


/-- The tail and the truncated inverse conspire to give the full
fundamental solution on the part of the line reached by the input. -/
theorem inverse_point (hl : 1 ≤ L) (h : Even.Test R φ) {y : ℝ} (hy : -R ≤ y) :
    backward R L (op L φ) y +
      (∫ t, Odd.tail t * backward R L (op L φ) (t+y)) = φ y := by
  let ψ := fun x => φ (x+y)
  have hc : ContDiff ℝ ∞ ψ := h.1.comp (contDiff_id.add contDiff_const)
  have hk : HasCompactSupport ψ := h.compact.comp_homeomorph (Homeomorph.addRight y)
  have ht := Causal.op_test h L
  have htr : op L ψ = fun x => op L φ (x+y) := op_translate L φ y
  have hg : Right 0 (Odd.g L) := by
    refine ⟨(Odd.laplace_g hl (by norm_num : (1:ℝ)<2)).1,ae_of_all _ fun t h' => ?_⟩
    exact Fundamental.g_nonpos _ _ (by linarith)
  have ha := Fundamental.inverse hl hc hk
  change (∫ x, applyJ (Odd.g L) x * op L ψ x) = _ at ha
  obtain ⟨hd,hd'⟩ := Fundamental.op_test L hc hk
  rw [integral_applyJ hg hd.continuous hd',htr] at ha
  rw [backward_exact ht _ hy]
  refine Eq.trans ?_ (ha.trans (by simp [ψ]))
  congr 1
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only
  rcases le_total 0 t with hn|hn
  · rw [backward_exact ht _ (by linarith : -R ≤ t+y)]
    simp only [add_assoc]
  · simp [Fundamental.tail_nonpos t hn]

theorem applyJ_against (hf : Right R f) (hc : Continuous φ) (hk : HasCompactSupport φ) :
    (∫ x, applyJ f x * φ x) =
      ∫ y, f y * (φ y + ∫ t, Odd.tail t * φ (t+y)) := by
  have ht := hf.conv damped_tail Fundamental.tail_nonpos
  have hi := (Fundamental.integrable_convolution_test hf.finite damped_tail hc hk).integral_prod_right
  have hi' : Integrable (fun y => f y * ∫ t, Odd.tail (t-y) * φ t) := by
    refine hi.congr (ae_of_all _ fun y => ?_)
    dsimp only
    simp only [mul_assoc,integral_const_mul]
  change (∫ x, (f x + (Odd.tail ⋆ f) x) * φ x) = _
  rw [swap Odd.tail f]
  simp only [add_mul]
  rw [integral_add (pair_int hf hc hk) (pair_int ht hc hk),
    Fundamental.convolution_test hf.finite damped_tail hc hk,
    ← integral_add (pair_int hf hc hk) hi']
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [← integral_add_right_eq_self (fun x => Odd.tail (x-y)*φ x) y]
  simp only [add_sub_cancel_right,mul_add]

theorem inverse (hr : 0 < R) (hl : 1 ≤ L) (hi : Integrable f)
    (hs : Even.Supported R f) (h : Even.Test R φ) :
    (∫ x, applyJ f x * op L (backward R L φ) x) = ∫ x, f x * φ x := by
  obtain ⟨hc,hk,_⟩ := backward_test h hr hl
  obtain ⟨hd,hd'⟩ := Fundamental.op_test L hc hk
  rw [applyJ_against (of_supported hi hs) hd.continuous hd',backward_op h hl]
  refine integral_congr_ae ?_
  filter_upwards [hs] with y hy
  by_cases hmem : y ∈ Icc (-R) R
  · rw [inverse_point hl h hmem.1]
  · rw [hy hmem,zero_mul,zero_mul]

end Stacks.Local
