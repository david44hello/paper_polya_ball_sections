-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.SmoothProjector

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Packets Stacks.Patch.Spectrum Metric
open scoped RealInnerProductSpace ENNReal
namespace Stacks.Short
variable {d : ℕ} {D : Set (Euc d)} {k : ℝ} (S : Patch.Spectrum D k)

def Projected (S : Patch.Spectrum D k) (x : Euc d) (C : ℝ) :=
  ∃ v : Euc d, ∀ n : ℕ, |(∑ j ∈ openBand S n, S.φ j x ^ 2) - mirrorPhase v n| ≤
    C * (1+n)^(d-1)

theorem windows_le (x : Euc d) {t : ℝ} (ht : 0 ≤ t) (I : Finset ℕ)
    (hi : ∀ j ∈ I, root D j ∈ Icc t (t+1)) :
    (∑ j ∈ I, S.φ j x ^ 2) ≤
      (∑ j ∈ openBand S (↑(⌊t⌋₊+2 : ℕ)), S.φ j x ^ 2) -
      ∑ j ∈ openBand S (↑⌊t⌋₊), S.φ j x ^ 2 := by
  let n := ⌊t⌋₊
  have hn : (n:ℝ) ≤ t := Nat.floor_le ht
  have hp : t < (n:ℝ)+1 := Nat.lt_floor_add_one _
  have hq : t+1 < (↑(n+2:ℕ):ℝ) := by push_cast;linarith
  have hu : Disjoint I (openBand S n) := by
    refine Finset.disjoint_left.mpr fun j hj he => ?_
    have hl := (mem_openBand S _ _).mp he
    have hm : (n:ℝ) ≤ Real.sqrt (dirichletEig0 D j) := hn.trans (hi j hj).1
    exact hl.not_ge ((Real.le_sqrt (Nat.cast_nonneg _) (dirichletEig0_nonneg _ _)).mp hm)
  have hv : I ∪ openBand S n ⊆ openBand S (↑(n+2:ℕ)) := by
    intro j hj
    apply (mem_openBand S _ _).mpr
    rcases Finset.mem_union.mp hj with he|he
    · have hm : Real.sqrt (dirichletEig0 D j) < (↑(n+2:ℕ):ℝ) := (hi j he).2.trans_lt hq
      exact (Real.sqrt_lt (dirichletEig0_nonneg _ _) (by positivity)).mp hm
    refine ((mem_openBand S _ _).mp he).trans_le ?_
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.le_add_right n 2) _
  rw [le_sub_iff_add_le,← Finset.sum_union hu]
  exact Finset.sum_le_sum_of_subset_of_nonneg hv (fun _ _ _ => sq_nonneg _)

theorem Projected.unit {x : Euc d} {C : ℝ} (hC : 0 ≤ C) (h : Projected S x C) :
    UnitBound S x ((4 * Stretch.c d * d + C+C)*3^(d-1)) := by
  obtain ⟨v,hv⟩ := h
  intro t ht I hi
  let n := ⌊t⌋₊
  have hm : (↑(n+2:ℕ):ℝ) = (n:ℝ)+2 := by push_cast; rfl
  have hh := phase_increment v (Nat.cast_nonneg (α := ℝ) n)
    (show (n:ℝ) ≤ (↑(n+2:ℕ):ℝ) by rw [hm];linarith)
  have h₁ := (abs_le.mp (hv (n+2))).2
  have h₂ := (abs_le.mp (hv n)).1
  have ha : 1+(↑(n+2:ℕ):ℝ) ≤ 3*(1+t) := by rw [hm];linarith [show (n:ℝ) ≤ t from Nat.floor_le ht]
  let B := (3*(1+t))^(d-1)
  have hq : C*(1+(↑(n+2:ℕ):ℝ))^(d-1) ≤ C*B :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ha _) hC
  have hr : C*(1+(n:ℝ))^(d-1) ≤ C*B :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) hC
  have hs : ((↑(n+2:ℕ):ℝ))^(d-1) ≤ B :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have he := mul_le_mul_of_nonneg_left hs (show 0 ≤ 4 * Stretch.c d * d from
    mul_nonneg (mul_nonneg (by norm_num) (Stretch.c_pos _).le) (by positivity))
  rw [show (↑(n+2:ℕ):ℝ) - n = 2 by linarith] at hh
  refine (windows_le S x ht I hi).trans ?_
  rw [mul_assoc,← mul_pow]
  change (∑ j ∈ openBand S (↑(n+2:ℕ)), S.φ j x ^ 2) - _ ≤ _ * B
  linarith only [h₁,h₂,hh,he,hq,hr]

end Stacks.Short
