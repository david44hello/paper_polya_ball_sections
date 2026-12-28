-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Stacks.Targets
public import Stacks.Joint

@[expose] public noncomputable section
open Drum Real MeasureTheory
namespace Stacks
namespace Moment

theorem isotropic_eq (A B : Domain) (l : ℝ) :
    isotropic A B l = Joint.freeResolventFourier B.carrier (d A B.dim/12) l := by
  rw [isotropic, power_integral, Joint.freeResolventFourier_eq_mathlib_fourier
    B.good.1.measurableSet]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  have h : d A B.dim/12*l^2 * radial B.dim ξ =
      4 * Real.pi^2 * (d A B.dim/12*l^2) * ‖ξ‖^2 := by
    rw [radial, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  dsimp only
  rw [h]
  rfl

/-- The smooth test inequality bounds both costs simultaneously at
the infimum of the squared error plus the weighted Dirichlet energy. -/
theorem gradient : Gradient := by
  intro A B _
  have hs : 0 < d A B.dim/12 := div_pos (dim_pos A B.dim) (by norm_num)
  apply trial_limit B hs
  intro v hv l hl
  rw [isotropic_eq]
  exact Joint.domain_freeResolventFourier_le B hs hl hv

end Moment
namespace Paper

/-- Theorem B1.1. Repeated factors and open sets on the line are allowed. -/
theorem products {ι : Type} [Fintype ι] (A : ι → Domain) {U : Domain}
    (h : U.Product A) (hn : 16 ≤ Fintype.card ι) {k : ℝ} (hk : 0 < k) :
    U.loss (U.time k)/1000 ≤ U.deficit k ∧ 0 < U.loss (U.time k)/1000 :=
  theorem_B1_1 Moment.gradient A h hn hk

/-- Theorem B1.2. The energy cutoff is closed in each assertion. -/
theorem stability {U A B : Domain} (hp : 2 ≤ A.dim) (hs : U.Splits A B)
    {k : ℝ} (hk : 0 < k) :
    let X := B.size * A.loss (U.time k)
    let Y := A.size * B.loss (U.time k)
    ((∀ u : ℝ, 0 < u → u ≤ k → 0 ≤ A.deficit u) → (X+Y)/17 ≤ U.deficit k) ∧
    ((∀ u : ℝ, 0 < u → u ≤ k → -A.meanDeficit 1 u / 2000 ≤ A.deficit u) →
      (X+Y)/24 ≤ U.deficit k) ∧
    (2 ≤ B.dim → max (X-15*Y) (Y-15*X) ≤ U.deficit k) :=
  theorem_B1_2 Moment.gradient hp hs hk

end Paper
end Stacks
