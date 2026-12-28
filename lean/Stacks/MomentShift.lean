-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.MomentBase

@[expose] public section
noncomputable section

open Drum Real
namespace Stacks.Moment

open MeasureTheory
variable (A : Domain)

theorem integrable_residual {v : Euc A.dim → ℝ} (hv : v ∈ testFunctions A.carrier) :
    IntegrableOn (fun y => (1 - v y)^2) A.carrier := by
  have h₀ : IntegrableOn (fun _ : Euc A.dim => (1 : ℝ)) A.carrier :=
    integrableOn_const A.good.2.2.ne
  have h₁ : Integrable v := hv.1.continuous.integrable_of_hasCompactSupport hv.2.1
  have h₂ : Integrable (fun y => v y ^ 2) :=
    (show Continuous (fun y => v y ^ 2) from hv.1.continuous.pow 2).integrable_of_hasCompactSupport
      (hv.2.1.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num))
  simp_rw [sub_sq, one_pow, mul_one]
  exact (h₀.sub (h₁.integrableOn.const_mul _)).add h₂.integrableOn

/-- Completing a square gives the shift directly on the form core. The
scaling makes the two gradient terms equal after clearing denominators. -/
theorem shift_cost {D : ℝ} (hD : 2 ≤ D) (X : ℝ) {v : Euc A.dim → ℝ}
    (hv : v ∈ testFunctions A.carrier) :
    D * (D - 1) * A.loss (D / 12) ≤
      (D - X)^2 * cost A.carrier ((D - 1) / 12) v + (D - 1) * X^2 * A.size := by
  let α := (D - X) / D
  have hD' : 0 < D := by linarith
  have hα : D * α = D - X := by unfold α; field_simp
  have hw := (testFunctions A.carrier).smul_mem α hv
  have hsq (z : ℝ) :
      D * (D - 1) * (1 - α * z)^2 ≤ (D - X)^2 * (1 - z)^2 + (D - 1) * X^2 := by
    have he : (D - X)^2 * (1 - z)^2 + (D - 1) * X^2 -
        D * (D - 1) * (1 - α * z)^2 = D * (α * z - (1 - X))^2 := by
      unfold α
      field_simp
      ring
    exact sub_nonneg.mp (he.symm ▸ mul_nonneg hD'.le (sq_nonneg _))
  have hc : IntegrableOn (fun _ : Euc A.dim => (D - 1) * X^2) A.carrier :=
    integrableOn_const A.good.2.2.ne
  have hi := integral_mono ((integrable_residual A hw).const_mul (D * (D - 1)))
    (((integrable_residual A hv).const_mul ((D - X)^2)).add hc)
    (fun y => hsq (v y))
  simp only [Pi.add_apply] at hi
  rw [integral_add ((integrable_residual A hv).const_mul _) hc,
    integral_const_mul, integral_const_mul, setIntegral_const, smul_eq_mul] at hi
  refine le_trans (mul_le_mul_of_nonneg_left
    (Drum.loss_le_cost (by positivity : 0 ≤ D / 12) hw)
    (mul_nonneg hD'.le (by linarith : 0 ≤ D - 1))) ?_
  unfold cost
  rw [energy_mul hv, mul_add, mul_add ((D - X)^2), add_right_comm _ _ (_ * _ * A.size)]
  have he : D * (D - 1) * (D / 12 * (α ^ 2 * energy v)) =
      (D - X)^2 * ((D - 1) / 12 * energy v) := by
    rw [← hα]
    ring
  rw [he]
  apply add_le_add_left
  rw [mul_comm ((D - 1) * X^2)]
  exact hi

/-- The concavity shift for the normalized resolvent, proved without
choosing a spectral measure or assuming existence of a minimizer. -/
theorem resolvent_shift {q : ℕ} (hq : 2 ≤ q) :
    1 - A.fraction ((d A q - 1) / 12) ≤ R A q := by
  let D := d A q
  let X := x A q
  have hD : 2 ≤ D := dim_two A hq
  have hX : X ≤ 1 := (x_bounds A q).2
  have h : 0 < D - X := by linarith
  have hv := A.size_pos
  have hx : A.loss (D / 12) = X * A.size := by
    unfold X x Domain.fraction
    exact (div_mul_cancel₀ _ hv.ne').symm
  have hl : (D - 1) * X * A.size / (D - X) ≤ A.loss ((D - 1) / 12) := by
    refine Drum.le_loss fun v hv' => ?_
    have hc := shift_cost A hD X hv'
    rw [hx] at hc
    apply (div_le_iff₀ h).2
    apply le_of_mul_le_mul_left _ h
    linarith only [hc]
  change 1 - A.loss ((D - 1) / 12) / A.size ≤ (1 - X) * D / (D - X)
  have h' := (div_le_iff₀ h).mp hl
  field_simp
  linarith only [h']

end Stacks.Moment
end
