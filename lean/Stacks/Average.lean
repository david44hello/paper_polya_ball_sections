-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
namespace Stacks.Average

private theorem tangent_fraction_le (t a r : ℝ)
    (ht : 0 ≤ t) (ha : 0 ≤ a) (hr : 0 < r) :
    t / (t + r) ≤ (a ^ 2 + r * t) / (a + r) ^ 2 := by
  have htr : 0 < t + r := by linarith
  have har : 0 < a + r := by linarith
  have har_sq : 0 < (a + r) ^ 2 := by positivity
  apply (div_le_div_iff₀ htr har_sq).2
  nlinarith only [mul_nonneg (le_of_lt hr) (sq_nonneg (t - a))]

theorem chord_projection {q : ℕ} (hq : 2 ≤ q) (r : ℝ) (hr : 0 < r)
    (x : Fin q → ℝ) (hx : ∀ i, 0 ≤ x i) :
    let S := ∑ i, x i
    let avg := ((q : ℝ) - 1) * S / q
    (∑ i, (S - x i) / ((S - x i) + r)) / q ≤ avg / (avg + r) := by
  let S : ℝ := ∑ i, x i
  let avg : ℝ := ((q : ℝ) - 1) * S / q
  change (∑ i, (S - x i) / ((S - x i) + r)) / (q : ℝ) ≤
    avg / (avg + r)
  have hq_real : (2 : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast hq
  have hqpos : (0 : ℝ) < (q : ℝ) := by linarith
  have hqne : (q : ℝ) ≠ 0 := ne_of_gt hqpos
  have hS : 0 ≤ S := by
    exact Finset.sum_nonneg (fun i _ => hx i)
  have ht (i : Fin q) : 0 ≤ S - x i := by
    apply sub_nonneg.mpr
    exact Finset.single_le_sum (fun j _ => hx j) (Finset.mem_univ i)
  have havg : 0 ≤ avg := by
    dsimp only [avg]
    exact div_nonneg
      (mul_nonneg (by linarith : 0 ≤ (q : ℝ) - 1) hS)
      (le_of_lt hqpos)
  have har : 0 < avg + r := by linarith
  have hsum : (∑ i, (S - x i)) = (q : ℝ) * avg := by
    calc
      (∑ i, (S - x i)) = (q : ℝ) * S - S := by
        simp only [Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, S]
      _ = (q : ℝ) * avg := by
        dsimp only [avg]
        field_simp [hqne]
  calc
    (∑ i, (S - x i) / ((S - x i) + r)) / (q : ℝ) ≤
        (∑ i, (avg ^ 2 + r * (S - x i)) / (avg + r) ^ 2) /
          (q : ℝ) := by
      exact div_le_div_of_nonneg_right
        (Finset.sum_le_sum (fun i _ =>
          tangent_fraction_le (S - x i) avg r (ht i) havg hr))
        (le_of_lt hqpos)
    _ = avg / (avg + r) := by
      rw [← Finset.sum_div, Finset.sum_add_distrib]
      simp only [Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      rw [← Finset.mul_sum, hsum]
      field_simp [hqne, ne_of_gt har]

end Stacks.Average
end
