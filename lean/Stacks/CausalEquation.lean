-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Stacks.Kernel
public import Stacks.CausalTail
@[expose] public noncomputable section

open MeasureTheory Set Filter Topology Real
open scoped ENNReal RealInnerProductSpace FourierTransform Convolution ContDiff
namespace Stacks.Causal
open Stationary
variable {R t : ℝ} {φ η f : ℝ → ℝ}


open Stacks.Even

def flip (φ : ℝ → ℝ) (x : ℝ) := φ (-x)

theorem flipped (h : Test R φ) : Test R (flip φ) := by
  refine ⟨h.1.comp (show ContDiff ℝ ∞ (fun x : ℝ => -x) by fun_prop),?_⟩
  have ht : tsupport (flip φ) ⊆ (fun x : ℝ => -x) ⁻¹' tsupport φ :=
    closure_minimal (fun x hx => subset_tsupport φ hx)
      ((isClosed_tsupport _).preimage continuous_neg)
  intro x hx
  have hh : -x ∈ Ioo (-R) R := h.2 (ht hx)
  constructor <;> linarith [hh.1,hh.2]

theorem flip_deriv (h : Test R φ) : deriv (flip φ) = -flip (deriv φ) := by
  funext x
  have hd := ((contDiff_infty_iff_deriv.mp h.1).1 (-x)).hasDerivAt
  have he := hd.comp x (hasDerivAt_id' x).neg
  change deriv (fun u => φ (-u)) x = -deriv φ (-x)
  simpa [Function.comp_def] using he.deriv

theorem flip_op (h : Test R φ) (L : ℕ) :
    op L (flip φ) = flip (op L φ) := by
  induction L with
  | zero => rfl
  | succ L ih =>
    have ht := op_test h L
    rw [op,op,ih,flip_deriv ht,deriv.neg',flip_deriv ht.deriv_test]
    ext x
    simp [flip]

def applyJ (f : ℝ → ℝ) (x : ℝ) := f x + (Odd.tail ⋆ f) x

theorem fold (hr : 0 < R) (hf : Integrable f) (hs : Supported R f)
    (h : Test R φ) :
    kernelPairing (-(1:ℝ)/2) (lineConv f (flip φ)) = π * ∫ x, applyJ f x * φ x := by
  have hi := fold_integrable hr hf hs h
  have hmul : Integrable (fun x => f x * φ x) := by
    simpa only [mul_comm] using h.integrable hf.locallyIntegrable
  have htail (x : ℝ) : (Odd.tail ⋆ f) x * φ x =
      ∫ t, Odd.tail t * (f (x-t) * φ x) := by
    change (∫ t, Odd.tail t * f (x-t)) * φ x = _
    rw [← integral_mul_const]
    simp only [mul_assoc]
  have h0 : lineConv f (flip φ) 0 = ∫ x, f x * φ x := by simp [lineConv,flip]
  have hp (t : ℝ) : Odd.tail t * lineConv f (flip φ) (-t) =
      ∫ x, Odd.tail t * (f (x-t) * φ x) := by
    rw [lineConv, ← integral_const_mul,
      ← integral_sub_right_eq_self (fun r => Odd.tail t * (f r * flip φ (-t-r))) t]
    simp only [flip,show ∀ x : ℝ, -(-t-(x-t)) = x from fun x => by ring]
  have hh : Integrable (fun x => (Odd.tail ⋆ f) x * φ x) := by
    simp_rw [htail]
    exact hi.integral_prod_right
  have hconv : Test (2*R+1) (lineConv f (flip φ)) :=
    (flipped h).convolve_test hf.locallyIntegrable hs
  rw [base hconv, h0]
  simp only [applyJ,add_mul]
  rw [integral_add hmul hh,← integral_neg_eq_self
    (fun x => Odd.tail (-x) * lineConv f (flip φ) x) volume]
  simp only [neg_neg,hp,htail]
  rw [integral_integral_swap hi]

/-- The interior distributional equation on the original centered interval.
Translation by R puts its left endpoint at zero. -/
def Interior (R : ℝ) (L : ℕ) (f : ℝ → ℝ) : Prop :=
  ∀ φ, Test R φ → (∫ x, applyJ f x * op L φ x) = 0

theorem equation (hr : 0 < R) (hf : Integrable f) (hs : Supported R f) (L : ℕ)
    (he : ∀ η, Test R η → kernelPairing ((L:ℝ)-1/2) (lineConv f η) = 0) :
    Interior R L f := by
  intro φ h
  have ht := flipped h
  have ha := pairing_op (ht.convolve_test hf.locallyIntegrable hs) L
  rw [op_conv hf.locallyIntegrable ht,flip_op h] at ha
  change kernelPairing _ (lineConv f (flip (op L φ))) =
    _ * kernelPairing _ (lineConv f (flip φ)) at ha
  rw [fold hr hf hs (op_test h L),he _ ht,mul_zero] at ha
  exact (mul_eq_zero.mp ha).resolve_left Real.pi_pos.ne'

end Stacks.Causal
