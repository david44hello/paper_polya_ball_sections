-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.OddArcsine
public import Stacks.OddLaplace

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Matrix

namespace Stacks.Odd


open Real

/-- Ordinary function part of the reflected kernel after removal of the
unit point mass at the origin. -/
def tail (x : ℝ) : ℝ := if 0 < x then
  2 / π * (∫ t in Ioo (0 : ℝ) 1, t * sinh (t * x) / √(1 - t ^ 2)) else 0

def dampedIntegrand (p x t : ℝ) : ℝ := if 0 < x then
  exp (-(p * x)) * (t * sinh (t * x) / √(1 - t ^ 2)) else 0

variable {p t : ℝ} {L : ℕ}

theorem damp_tail (p x : ℝ) :
    damp p tail x = 2 / π * ∫ t in Ioo (0 : ℝ) 1, dampedIntegrand p x t := by
  by_cases hx : 0 < x
  · simp only [damp, tail, dampedIntegrand, ite_eq_left hx, integral_const_mul]
    ring
  · simp [damp, tail, dampedIntegrand, hx]

theorem dampedIntegrand_inner (hp : 1 < p) (ht : t ∈ Ioo (0 : ℝ) 1) :
    Integrable (fun x => dampedIntegrand p x t) ∧
    (∫ x, dampedIntegrand p x t) = t ^ 2 / (p ^ 2 - t ^ 2) / √(1 - t ^ 2) := by
  have hp' : 0 < p - t := by linarith [ht.2]
  have hp'' : 0 < p + t := by linarith [ht.1]
  have he : (fun x => dampedIntegrand p x t) = fun x =>
      t / (2 * √(1 - t ^ 2)) * (damp (p - t) heaviside x - damp (p + t) heaviside x) := by
    funext x
    by_cases hx : 0 < x
    · simp only [dampedIntegrand, damp, heaviside, step, ite_eq_left hx, mul_one,
        Real.sinh_eq, show -((p - t) * x) = -(p * x) + t * x by ring,
        show -((p + t) * x) = -(p * x) + -(t * x) by ring, Real.exp_add]
      ring
    · simp [dampedIntegrand, damp, heaviside, step, hx]
  have h₁ := damp_heaviside_integrable hp'
  have h₂ := damp_heaviside_integrable hp''
  rw [he, integral_const_mul, integral_sub h₁ h₂]
  refine ⟨(h₁.sub h₂).const_mul _, ?_⟩
  change _ * (laplace (p - t) heaviside - laplace (p + t) heaviside) = _
  rw [laplace_heaviside hp', laplace_heaviside hp'', sq_sub_sq]
  field_simp
  ring

theorem dampedIntegrand_integrable (hp : 1 < p) :
    Integrable (Function.uncurry (dampedIntegrand p))
      (volume.prod (volume.restrict (Ioo 0 1))) := by
  have hm : Measurable (Function.uncurry (dampedIntegrand p)) := by
    unfold Function.uncurry dampedIntegrand
    exact Measurable.ite (measurableSet_lt measurable_const measurable_fst)
      (by fun_prop) measurable_const
  refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · exact (ae_restrict_mem measurableSet_Ioo).mono fun _ ht => (dampedIntegrand_inner hp ht).1
  have hi : IntegrableOn (fun t : ℝ => t ^ 2 / (p ^ 2 - t ^ 2) / √(1 - t ^ 2))
      (Ioo 0 1) := by
    apply Integrable.of_integral_ne_zero
    intro hz
    have he := multiplier_identity hp
    rw [hz, mul_zero, add_zero] at he
    have hs : 0 < p ^ 2 - 1 := by nlinarith
    have hp' : 0 < p := by linarith
    have ht : √(p ^ 2 - 1) < p := (Real.sqrt_lt' hp').mpr (by linarith)
    exact (one_lt_div (Real.sqrt_pos.mpr hs) |>.mpr ht).ne he
  apply hi.integrable.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [← (dampedIntegrand_inner hp ht).2]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  change dampedIntegrand p x t = ‖dampedIntegrand p x t‖
  rw [Real.norm_eq_abs]
  symm
  apply abs_of_nonneg
  unfold dampedIntegrand
  split
  · rename_i hx
    have ht' := ht.1
    have := Real.sinh_nonneg_iff.mpr (mul_pos ht' hx).le
    positivity
  · exact le_rfl

/-- The unit term is the transform of the point mass. Fubini for the
function part is justified by joint integrability after damping. -/
theorem laplace_causal (hp : 1 < p) :
    Integrable (damp p tail) ∧ 1 + laplace p tail = p / √(p ^ 2 - 1) := by
  have hi := dampedIntegrand_integrable hp
  have he : damp p tail = fun x => 2 / π * ∫ t in Ioo (0 : ℝ) 1, dampedIntegrand p x t :=
    funext (damp_tail p)
  rw [laplace, he, integral_const_mul, integral_integral_swap hi]
  refine ⟨hi.integral_prod_left.const_mul _, ?_⟩
  have h : (∫ t in Ioo (0 : ℝ) 1, ∫ x, dampedIntegrand p x t) =
      ∫ t in Ioo (0 : ℝ) 1, t ^ 2 / (p ^ 2 - t ^ 2) / √(1 - t ^ 2) :=
    setIntegral_congr_fun measurableSet_Ioo fun _ ht => (dampedIntegrand_inner hp ht).2
  rw [h]
  exact multiplier_identity hp

/-- Scalar inverse identity. This assertion does not invoke uniqueness
of Laplace transforms of distributions. -/
theorem inverse_multiplier (hL : 1 ≤ L) (hp : 1 < p) :
    laplace p (g L) * (p ^ 2 - 1) ^ L * (1 + laplace p tail) = 1 := by
  have hs : 0 < p ^ 2 - 1 := by nlinarith
  have hp' : 0 < p := by linarith
  rw [(laplace_g hL hp).2, (laplace_causal hp).2, Real.rpow_sub hs, Real.rpow_natCast,
    ← Real.sqrt_eq_rpow]
  field_simp

end Stacks.Odd

end
