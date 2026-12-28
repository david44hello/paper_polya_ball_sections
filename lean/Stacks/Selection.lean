-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Drum.Analysis

@[expose] public section

namespace Stacks.Selection

/-- Proposition B5.1 in the two orders, with the sharp coefficient retained. -/
def Balance (d x y δ : ℝ) : Prop :=
  x - 14.9 * ((1-x)*d/(d-x)) * y ≤ δ

/-- The odds of the remaining factors dominate m times the least individual odds. -/
theorem least_odds {ι : Type*} (s : Finset ι) (u : ι → ℝ) (x y : ℝ)
    (hu : ∀ i ∈ s, y ≤ u i ∧ u i < 1) (hy : y < 1)
    (hsum : ∑ i ∈ s, u i / (1-u i) ≤ x / (1-x)) :
    (s.card : ℝ) * (y / (1-y)) ≤ x / (1-x) := by
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply le_trans _ hsum
  refine Finset.sum_le_sum fun i hi => ?_
  obtain ⟨hl, hr⟩ := hu i hi
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  linarith

/-- Convert the separate Jensen estimate into a bound that survives near total loss. -/
theorem weighted {m x y : ℝ} (hX : x < 1) (hy : 0 ≤ y) (hY : y < 1)
    (hodds : m * (y / (1-y)) ≤ x / (1-x)) :
    (m+x) * ((1-x)*y) ≤ x := by
  rw [← mul_div_assoc, div_le_div_iff₀ (by linarith) (by linarith)] at hodds
  nlinarith [mul_nonneg (sq_nonneg x) hy]

theorem compare {m x y : ℝ} (hm : 1 ≤ m) (hX : x < 1)
    (hy : 0 ≤ y) (hY : y < 1) (hodds : m * (y / (1-y)) ≤ x / (1-x)) :
    y ≤ x := by
  have h : y / (1-y) ≤ x / (1-x) :=
    (le_mul_of_one_le_left (div_nonneg hy (by linarith)) hm).trans hodds
  rw [div_le_div_iff₀ (by linarith) (by linarith)] at h
  linarith

/-- The two thresholds use the same argument, with different lower bounds
on the number of remaining factors and the ambient dimension. -/
theorem split {m d x y δ c b : ℝ} (hb : 0 < b) (hd : b + 1 ≤ d)
    (hx : 0 ≤ x) (hX : x < 1) (hy : 0 ≤ y) (hY : y < 1)
    (hodds : m * (y / (1-y)) ≤ x / (1-x)) (hc : 0 ≤ c)
    (hnum : 14.9 * (1+x/b) ≤ c * (m+x)) (hbal : Balance d x y δ) :
    (1-c) * x ≤ δ := by
  have hp : 0 < d-x := by linarith
  have hw := weighted hX hy hY hodds
  have hdiv : d/(d-x) ≤ 1+x/b := by
    rw [div_le_iff₀ hp]
    field_simp
    nlinarith [mul_nonneg hx (show 0 ≤ d-x-b by linarith)]
  have hcost : 14.9 * ((1-x)*d/(d-x)) * y ≤ c*x := by
    calc
      _ = (14.9 * (d/(d-x))) * ((1-x)*y) := by ring
      _ ≤ (c * (m+x)) * ((1-x)*y) := by
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg (by linarith) hy)
        exact (mul_le_mul_of_nonneg_left hdiv (by norm_num : (0:ℝ) ≤ 14.9)).trans hnum
      _ ≤ c*x := by rw [mul_assoc] ; exact mul_le_mul_of_nonneg_left hw hc
  unfold Balance at hbal
  linarith

/-- The case of at least sixteen factors, each of dimension at least two. -/
theorem large {m d x y z δ : ℝ} (hm : 15 ≤ m) (hd : 32 ≤ d)
    (hx : 0 ≤ x) (hX : x < 1) (hy : 0 ≤ y) (hY : y < 1)
    (hodds : m * (y / (1-y)) ≤ x / (1-x)) (hz : z ≤ x+y)
    (hbal : Balance d x y δ) : z / 1000 ≤ δ := by
  have h := split (b := 31) (c := 0.998) (by norm_num) (by linarith)
    hx hX hy hY hodds (by norm_num) (by linarith) hbal
  linarith [compare (by linarith : 1 ≤ m) hX hy hY hodds]

/-- The fifteen-factor estimate needed before adjoining one line. -/
theorem near {m d x y z δ : ℝ} (hm : 14 ≤ m) (hd : 30 ≤ d)
    (hx : 0 ≤ x) (hX : x < 1) (hy : 0 ≤ y) (hY : y < 1)
    (hodds : m * (y / (1-y)) ≤ x / (1-x)) (hz : x ≤ z)
    (hbal : Balance d x y δ) : -0.065 * z ≤ δ := by
  have h := split (b := 29) (c := 1.065) (by norm_num) (by linarith)
    hx hX hy hY hodds (by norm_num) (by linarith) hbal
  linarith

end Stacks.Selection
