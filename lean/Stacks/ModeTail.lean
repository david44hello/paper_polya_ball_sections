-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.LocalHeat

@[expose] public noncomputable section
open Drum MeasureTheory Set Filter Topology

namespace Stacks.LocalCount

/-- Rapid decay at any positive scale absorbs the polynomial mode weight. -/
theorem summable_mode {d : ℕ} {U : Set (Euc d)} {k r : ℝ}
    (S : Patch.Spectrum U k) (hr : 0 < r) {f : ℝ → ℝ}
    (hf : ∀ n : ℕ, ∃ C : ℝ, ∀ s : ℝ, (1+|s|)^n * |f s| ≤ C) :
    Summable (fun j : ℕ => |f (r * Real.sqrt (dirichletEig0 U j))| *
      (1 + Real.sqrt (dirichletEig0 U j)) ^ d) := by
  let A := constant d * vol U
  let a := min 1 r
  have ha : 0 < a := lt_min one_pos hr
  obtain ⟨C, hC⟩ := hf (3*d)
  have hs : Summable (fun j : ℕ => 1 / (j : ℝ)^2) :=
    Real.summable_one_div_nat_pow.mpr (by decide)
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_
    (((summable_nat_add_iff 1).mpr hs).mul_left (A^2 * C / a^(3*d)))
  intro j
  let t := Real.sqrt (dirichletEig0 U j)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  -- Count all modes through j using the same basis at cutoff 1 + t.
  have hj : (j : ℝ) + 1 ≤ A * (1+t)^d := by
    let T : Patch.Spectrum U (1+t) := ⟨S.dim, S.domain, S.b, S.φ, S.basis⟩
    have h := local_heat T (by positivity) U S.domain.1.measurableSet
    rw [T.mass, inter_self, mul_right_comm] at h
    refine le_trans ?_ h
    norm_cast
    apply (le_dirichletCount_iff_eig_le S.dim S.domain (Nat.succ_pos j)).mpr
    change dirichletEig0 U j ≤ (1+t)^2
    calc
      dirichletEig0 U j = t^2 := (Real.sq_sqrt (dirichletEig0_nonneg U j)).symm
      _ ≤ (1+t)^2 := pow_le_pow_left₀ ht (le_add_of_nonneg_left zero_le_one) 2
  have hscale : a * (1+t) ≤ 1 + |r*t| := by
    rw [mul_add, mul_one, abs_of_nonneg (mul_nonneg hr.le ht)]
    exact add_le_add (min_le_left _ _) (mul_le_mul_of_nonneg_right (min_le_right _ _) ht)
  rw [Nat.cast_add, Nat.cast_one, ← mul_div_assoc, mul_one,
    le_div_iff₀ (by positivity), le_div_iff₀ (pow_pos ha _)]
  calc
    |f (r*t)| * (1+t)^d * ((j : ℝ)+1)^2 * a^(3*d)
        ≤ |f (r*t)| * (1+t)^d * (A * (1+t)^d)^2 * a^(3*d) := by gcongr
    _ = A^2 * ((a * (1+t))^(3*d) * |f (r*t)|) := by
      rw [mul_pow a, Nat.mul_comm 3 d, pow_mul (1+t) d 3]
      ring
    _ ≤ A^2 * ((1 + |r*t|)^(3*d) * |f (r*t)|) := by gcongr
    _ ≤ A^2 * C := mul_le_mul_of_nonneg_left (hC (r*t)) (sq_nonneg A)

end Stacks.LocalCount
