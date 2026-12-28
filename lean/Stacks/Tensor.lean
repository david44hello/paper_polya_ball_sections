-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.Means
public import Drum.Proofs.Scale
public import Stacks.Regroup
public import Stacks.TensorTrial
public import Stacks.TensorVariance

@[expose] public section

open Drum MeasureTheory Set
open scoped ContDiff ENNReal

noncomputable section
namespace Stacks.Tensor

/-! # Resolvent fractions on a product

The reciprocal of the remaining fraction is the infimum of the normalized form
over mean-one core tests. The marginals of a product-domain test give the lower
bound on this infimum in `reciprocal_add`. Products of factor tests give the
upper bound in `reciprocal_mul`. Both estimates allow arbitrary coordinate order.
-/

variable {U A B : Domain} {s : ℝ}

namespace Split

variable (c : Split U A B) {u : Euc U.dim → ℝ}

/-- Averaging contracts the square norm of each retained derivative. -/
theorem kinetic_marginal (hu : u ∈ testFunctions U.carrier) :
    kinetic A (c.marginal u) ≤ ∑ i, square U (pd (c.left i) u) := by
  apply Finset.sum_le_sum
  intro i _
  rw [c.pd_marginal hu]
  exact c.square_marginal_le (pd_test hu _)

theorem form_marginals (hs : 0 ≤ s) (hu : u ∈ testFunctions U.carrier)
    (hm : (∫ z, u z ∂prob U) = 1) :
    form A s (c.marginal u) + form B s (c.flip.marginal u) ≤ form U s u + 1 := by
  have hk : kinetic A (c.marginal u) + kinetic B (c.flip.marginal u) ≤ kinetic U u := by
    rw [c.kinetic_split]
    exact add_le_add (c.kinetic_marginal hu) (c.flip.kinetic_marginal hu)
  unfold form
  linarith [c.square_marginals hu hm, mul_le_mul_of_nonneg_left hk hs]

end Split

theorem reciprocal_add (h : U.Splits A B) (hs : 0 ≤ s) :
    1 / (1 - A.fraction s) + 1 / (1 - B.fraction s) - 1 ≤ 1 / (1 - U.fraction s) := by
  obtain ⟨c⟩ := split_nonempty h
  apply le_reciprocal hs (fraction_lt U hs)
  intro u hu hm
  have ha := reciprocal_le_form hs (fraction_lt A hs) (c.marginal_test hu)
    ((c.integral_marginal hu).trans hm)
  have hb := reciprocal_le_form hs (fraction_lt B hs) (c.flip.marginal_test hu)
    ((c.flip.integral_marginal hu).trans hm)
  exact sub_le_iff_le_add.mpr ((add_le_add ha hb).trans (c.form_marginals hs hu hm))

/-- Section B6, the odds inequality for two factors, on the smooth compact
Dirichlet core. The complementary subadditivity bound is `subadditive`. -/
theorem odds (h : U.Splits A B) (hs : 0 < s) :
    A.fraction s / (1 - A.fraction s) + B.fraction s / (1 - B.fraction s) ≤
      U.fraction s / (1 - U.fraction s) := by
  have he (D : Domain) : D.fraction s / (1 - D.fraction s) =
      1 / (1 - D.fraction s) - 1 := by
    have hd := sub_pos.mpr (fraction_lt D hs.le)
    field_simp
    ring
  rw [he A, he B, he U]
  linarith [reciprocal_add h hs.le]

/-- Section B6, subadditivity of the fraction lost. -/
theorem subadditive (h : U.Splits A B) (hs : 0 < s) :
    U.fraction s ≤ A.fraction s + B.fraction s := by
  have hn (D : Domain) : 0 ≤ D.fraction s := div_nonneg (D.loss_bounds hs.le).1 D.size_pos.le
  linarith [remaining_mul h hs.le, mul_nonneg (hn A) (hn B)]

end Stacks.Tensor
end
