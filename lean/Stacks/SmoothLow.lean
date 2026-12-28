-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.SmoothSlices

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Metric Stacks.Packets Stacks.Patch.Spectrum
open scoped ContDiff
namespace Stacks.Short
variable {d : ℕ} {D : Set (Euc d)} {k : ℝ} (S : Patch.Spectrum D k) {x : Euc d}

def price (d : ℕ) (C : ℝ) := 9*C + LocalCount.constant d * (C+2)^d

theorem price_pos {C : ℝ} (hC : 1 ≤ C) : 0 < price d C := by
  have := LocalCount.constant_pos d
  unfold price
  positivity

theorem slices_unit {C : ℝ} (hC : 1 ≤ C) (hs : ∀ n : ℕ, C ≤ n → SliceBound S x n C)
    (hl : (retune S (C+2)).ρ x ≤ LocalCount.constant d*(C+2)^d) :
    UnitBound S x (price d C) := by
  intro t ht I hi
  have hp := LocalCount.constant_pos d
  have ha := Nat.floor_le ht
  have hb := Nat.lt_floor_add_one t
  by_cases h : C ≤ (⌊t⌋₊:ℝ)
  · refine ((hs _ h).window S (hC.trans h) ha hb I hi).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul (le_add_of_nonneg_right (by positivity))
      (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity) (price_pos hC).le
  have hsub : I ⊆ (retune S (C+2)).active := by
    intro m hm
    apply ((retune S (C+2)).mem_active m).mpr
    apply (Real.sqrt_le_left (by positivity)).mp
    exact (hi m hm).2.trans (by linarith)
  have hu : ∑ m ∈ I, S.φ m x ^ 2 ≤ (retune S (C+2)).ρ x :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
  exact (hu.trans hl).trans ((le_add_of_nonneg_left (by positivity : 0 ≤ 9*C)).trans
    (le_mul_of_one_le_right (price_pos hC).le (one_le_pow₀ (by linarith))))

def LocalSlices (d : ℕ) :=
  2 ≤ d → ∀ (a : Euc d) (r : ℝ), 0 < r →
    ∀ (D : ℕ → Set (Euc d)) (q : ℕ → ℝ)
      (S : ∀ j, Patch.Spectrum (D j) (q j)),
    (∀ j, Stretch.Smooth (D j)) →
    (∀ n : ℕ, ∃ C : ℝ, ∀ᶠ j in atTop, Graph (D j) a r n C) →
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ j in atTop, ∀ n : ℕ, C ≤ n → ∀ᵐ x,
      x ∈ ball a (r/2) → SliceBound (S j) x n C

theorem LocalSlices.unit (H : LocalSlices d) (hd : 2 ≤ d) (a : Euc d) {r : ℝ} (hr : 0 < r)
    (U : ℕ → Set (Euc d)) (q : ℕ → ℝ) (T : ∀ j, Patch.Spectrum (U j) (q j))
    (hD : ∀ j, Stretch.Smooth (U j))
    (hg : ∀ n : ℕ, ∃ C : ℝ, ∀ᶠ j in atTop, Graph (U j) a r n C) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j in atTop, ∀ᵐ x,
      x ∈ ball a (r/2) → UnitBound (T j) x C := by
  obtain ⟨C,hC,hh⟩ := H hd a r hr U q T hD hg
  refine ⟨price d C,(price_pos hC).le,?_⟩
  filter_upwards [hh] with j hj
  have he : ∀ᵐ x, ∀ n : ℕ, C ≤ n → x ∈ ball a (r/2) → SliceBound (T j) x n C := by
    rw [ae_all_iff]
    intro n
    by_cases h : C ≤ n
    · exact (hj n h).mono fun _ h' _ => h'
    exact .of_forall fun _ h' => (h h').elim
  filter_upwards [he,LocalCount.kernel (retune (T j) (C+2)) (by positivity)] with x hx hl ha
  exact slices_unit _ hC (fun n hn => hx n hn ha) hl

end Stacks.Short
