-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core

@[expose] public section

noncomputable section

namespace Stacks.Wave

open Drum
open Filter MeasureTheory Metric

/-- For a nonempty set whose Dirichlet eigenvalues are nondecreasing and tend
to infinity, the `k`-th eigenvalue is at most `E` precisely when the closed
count at `E` is at least `k`. This includes all multiplicities at `E`. -/
theorem dirichletEig_le_iff_le_dirichletCount {d : ℕ} {U : Set (Euc d)}
    (hne : U ≠ ∅) (hmono : Monotone (dirichletEig0 U))
    (htop : Tendsto (dirichletEig0 U) atTop atTop)
    {k : ℕ} (hk : 1 ≤ k) (E : ℝ) :
    dirichletEig U k ≤ E ↔ k ≤ dirichletCount U E := by
  classical
  have hex : ∃ j : ℕ, E < dirichletEig0 U j :=
    (htop.eventually_gt_atTop E).exists
  have hcut (i : ℕ) : dirichletEig0 U i ≤ E ↔ i < Nat.find hex := by
    constructor
    · intro hi
      exact lt_of_not_ge fun h =>
        (Nat.find_spec hex).not_ge ((hmono h).trans hi)
    · intro hi
      exact le_of_not_gt (Nat.find_min hex hi)
  have hrange : {i : ℕ | dirichletEig0 U i ≤ E} =
      (Finset.range (Nat.find hex) : Set ℕ) := by
    ext i
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_range, hcut]
  rw [dirichletCount, ite_eq_right hne, hrange, Set.ncard_coe_finset,
    Finset.card_range, dirichletEig, hcut]
  omega

/-- In positive dimension, inversion of the Weyl term at positive volume `V`
and energy `E` gives the exact threshold `4π² (x / (ω_d V))^(2/d)` for every
nonnegative real `x`. -/
theorem lt_weylTerm_iff {d : ℕ} (hd : 0 < d) {x V E : ℝ}
    (hx : 0 ≤ x) (hV : 0 < V) (hE : 0 < E) :
    x < unitBallVol d / (2 * Real.pi) ^ d * V * E ^ ((d : ℝ) / 2) ↔
      4 * Real.pi ^ 2 * (x / (unitBallVol d * V)) ^ (2 / (d : ℝ)) < E := by
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hπ : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  have hω : 0 < unitBallVol d :=
    ENNReal.toReal_pos
      (Metric.measure_ball_pos volume (0 : Euc d) zero_lt_one).ne'
      measure_ball_lt_top.ne
  have hωV : 0 < unitBallVol d * V := mul_pos hω hV
  have hq : 0 ≤ x / (unitBallVol d * V) := div_nonneg hx hωV.le
  have hr : 0 ≤ (x / (unitBallVol d * V)) ^ (2 / (d : ℝ)) :=
    Real.rpow_nonneg hq _
  have hbase : 0 ≤ 4 * Real.pi ^ 2 := by positivity
  have hpow : (4 * Real.pi ^ 2) ^ ((d : ℝ) / 2) =
      (2 * Real.pi) ^ d := by
    rw [show 4 * Real.pi ^ 2 = (2 * Real.pi) ^ 2 by ring,
      ← Real.rpow_natCast_mul hπ.le, Nat.cast_ofNat,
      show (2 : ℝ) * ((d : ℝ) / 2) = (d : ℝ) by ring,
      Real.rpow_natCast]
  have hexp : 2 / (d : ℝ) * ((d : ℝ) / 2) = 1 := by
    rw [div_mul_div_cancel₀ hd'.ne', div_self two_ne_zero]
  rw [← Real.rpow_lt_rpow_iff (mul_nonneg hbase hr) hE.le (half_pos hd'),
    Real.mul_rpow hbase hr, hpow, ← Real.rpow_mul hq, hexp, Real.rpow_one]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, lt_div_iff₀' (pow_pos hπ d),
    ← mul_div_assoc, div_lt_iff₀' hωV]

/-- The equivalence in Theorem 1.1. For an open set of finite positive volume,
the strict bound `N_U(E) < ω_d |U| E^(d/2) / (2π)^d` at every positive energy
is equivalent to `λ_k(U) > 4π² (k / (ω_d |U|))^(2/d)` for every `k ≥ 1`.

The zero-indexed Dirichlet eigenvalues are assumed to be nondecreasing,
strictly positive and divergent to infinity. The equivalence holds in every
positive dimension independently of the geometry of the sections. -/
theorem dirichletCount_lt_iff_dirichletEig_gt {d : ℕ} (hd : 0 < d)
    {U : Set (Euc d)} (hU : IsFiniteVolOpen U)
    (hmono : Monotone (dirichletEig0 U))
    (hpos : ∀ i : ℕ, 0 < dirichletEig0 U i)
    (htop : Tendsto (dirichletEig0 U) atTop atTop) :
    (∀ E : ℝ, 0 < E →
      (dirichletCount U E : ℝ) <
        unitBallVol d / (2 * Real.pi) ^ d * vol U * E ^ ((d : ℝ) / 2)) ↔
    (∀ k : ℕ, 1 ≤ k →
      4 * Real.pi ^ 2 *
        ((k : ℝ) / (unitBallVol d * vol U)) ^ (2 / (d : ℝ)) <
          dirichletEig U k) := by
  have hne : U ≠ ∅ := by
    intro he
    exact hU.2.1.ne' (by rw [he, measure_empty])
  have hV : 0 < vol U := ENNReal.toReal_pos hU.2.1.ne' hU.2.2.ne
  constructor
  · intro hcount k hk
    have heigpos : 0 < dirichletEig U k := hpos (k - 1)
    have hle : k ≤ dirichletCount U (dirichletEig U k) :=
      (dirichletEig_le_iff_le_dirichletCount hne hmono htop hk
        (dirichletEig U k)).mp le_rfl
    apply (lt_weylTerm_iff hd (Nat.cast_nonneg k) hV heigpos).mp
    exact lt_of_le_of_lt (Nat.cast_le.mpr hle) (hcount _ heigpos)
  · intro heig E hE
    apply (lt_weylTerm_iff hd (Nat.cast_nonneg (dirichletCount U E)) hV hE).mpr
    rcases Nat.eq_zero_or_pos (dirichletCount U E) with hzero | hk
    · have hα : 0 < 2 / (d : ℝ) := div_pos two_pos (Nat.cast_pos.mpr hd)
      rw [hzero, Nat.cast_zero, zero_div, Real.zero_rpow hα.ne', mul_zero]
      exact hE
    · have hle : dirichletEig U (dirichletCount U E) ≤ E :=
        (dirichletEig_le_iff_le_dirichletCount hne hmono htop hk E).mpr le_rfl
      exact (heig _ hk).trans_le hle

end Stacks.Wave

end
