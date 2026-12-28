-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Stacks.ProfileCore

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal ComplexConjugate FourierTransform
namespace Stacks.Radial
open Stationary
variable {R : ℝ} {s m : ℕ} {F G : ℂ → ℂ}


/-- Ordinary radial Plancherel data, with the power s = m - 1. -/
def energy (s : ℕ) (F G : ℂ → ℂ) (q : ℝ) :=
  q^s * ((1+q^2) * ‖F ((q^2 : ℝ):ℂ)‖^2 + ‖G ((q^2 : ℝ):ℂ)‖^2)

def q (x : ℝ) := √(1+x^2)

theorem q_pos (x : ℝ) : 0 < q x := by unfold q; positivity

theorem q_sq (x : ℝ) : q x ^ 2 = 1 + x^2 := Real.sq_sqrt (by positivity)

theorem derivative (x : ℝ) : HasDerivAt q (x / q x) x := by
  have h := ((hasDerivAt_pow 2 x).const_add 1).sqrt (by positivity)
  convert h using 1 <;> try rfl
  norm_num [q]
  ring

theorem change_height (h : IntegrableOn (energy s F G) (Ioi 0)) :
    IntegrableOn (fun x => |x / q x| * energy s F G (q x)) (Ioi 1) := by
  have hi : InjOn q (Ioi 1) := by
    intro x hx y hy he
    have hq := q_sq x
    rw [he,q_sq] at hq
    nlinarith [show 1 < x from hx,show 1 < y from hy]
  have him : q '' Ioi 1 ⊆ Ioi 0 := by rintro _ ⟨x,_,rfl⟩; exact q_pos _
  exact (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun x _ => (derivative x).hasDerivWithinAt) hi _).mp (h.mono_set him)

def value (F G : ℂ → ℂ) (x : ℝ) :=
  combinedProfile F G ((x : ℂ) * Complex.I)

theorem value_eq (F G : ℂ → ℂ) (x : ℝ) :
    value F G x = G ((q x ^ 2 : ℝ) : ℂ) + (x : ℂ) * Complex.I * F ((q x ^ 2 : ℝ) : ℂ) := by
  rw [value,combinedProfile,mul_pow,Complex.I_sq,q_sq]
  push_cast
  ring_nf

theorem symmetry (hf : ∀ r : ℝ, (F r).im = 0) (hg : ∀ r : ℝ, (G r).im = 0) (x : ℝ) :
    value F G (-x) = conj (value F G x) := by
  have hr {A : ℂ → ℂ} (ha : ∀ r : ℝ, (A r).im = 0) (r : ℝ) :
      conj (A r) = A r := by apply Complex.ext <;> simp [ha]
  simp only [value_eq,q_sq,neg_sq,map_add,map_mul,Complex.ofReal_neg,Complex.conj_I,
    Complex.conj_ofReal,hr hf,hr hg]
  ring

theorem comparison (s : ℕ) (F G : ℂ → ℂ) {x : ℝ} (hx : 1 < x) :
    (1+|x|)^s * ‖value F G x‖^2 ≤ (2:ℝ)^s * 4 * (|x / q x| * energy s F G (q x)) := by
  have hx₀ : 0 < x := by linarith
  have hq := q_pos x
  have h₁ : 1+|x| ≤ 2*q x := by rw [abs_of_pos hx₀]; nlinarith [q_sq x]
  have h₂ : 1 ≤ 2*|x / q x| := by
    rw [abs_of_pos (div_pos hx₀ hq),← mul_div_assoc,le_div_iff₀ hq]
    nlinarith [q_sq x]
  let u := F ((q x ^ 2 : ℝ) : ℂ)
  let v := G ((q x ^ 2 : ℝ) : ℂ)
  let A := (1+q x ^ 2)*‖u‖^2 + ‖v‖^2
  have ha : 0 ≤ A := by unfold A; positivity
  have h₃ : ‖value F G x‖^2 ≤ 2*A := by
    rw [value_eq]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
    change (‖v‖ + ‖(x:ℂ)*Complex.I*u‖)^2 ≤ 2*A
    rw [norm_mul,norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx₀,mul_one]
    unfold A
    rw [q_sq]
    nlinarith [sq_nonneg (‖v‖-x*‖u‖),sq_nonneg ‖u‖]
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) h₁ s) h₃
    (sq_nonneg _) (by positivity)).trans ?_
  rw [mul_pow]
  change 2^s * q x ^ s * (2*A) ≤ 2^s * 4 * (|x/q x| * (q x ^ s * A))
  linarith only [mul_le_mul_of_nonneg_right h₂
    (by positivity : 0 ≤ (2:ℝ)^s * q x ^ s * (2*A))]

end Stacks.Radial
