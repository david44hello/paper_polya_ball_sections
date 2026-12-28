-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.Regroup
public import Stacks.Tensor
public import Stacks.Two

@[expose] public noncomputable section
open Drum
namespace Stacks.Domain

/-- Spectral separation of Dirichlet counts on Cartesian products. -/
def CountSeparation : Prop :=
  ∀ {U A B : Domain}, U.Splits A B → ∀ E : ℝ, 0 < E →
    (dirichletCount U.carrier E : ℝ) =
      ∑ j ∈ B.active E, (dirichletCount A.carrier (B.leftOver E j) : ℝ)

theorem product_lower {U A B : Domain} (h : U.Splits A B) {s : ℝ} (hs : 0 < s) :
    A.fraction s ≤ U.fraction s := by
  have ha := sub_pos.mpr (Tensor.fraction_lt A hs.le)
  have hb := sub_pos.mpr (Tensor.fraction_lt B hs.le)
  have hu := sub_pos.mpr (Tensor.fraction_lt U hs.le)
  have hh := (le_add_of_nonneg_right (div_pos (B.fraction_positive hs) hb).le).trans
    (Tensor.odds h hs)
  rw [div_le_div_iff₀ ha hu] at hh
  linarith

/-- The prospective all-frequency form of Proposition B5.1. -/
def BalanceEstimate : Prop :=
  ∀ {U A B : Domain}, U.Splits A B → 2 ≤ B.dim → ∀ {k : ℝ}, 0 < k → U.Comparison A B k

theorem separated {U A B : Domain} (sep : CountSeparation) (h : U.Splits A B) :
    U.Separated A B := ⟨h, Regroup.splits_size h, sep h⟩

/-- If all factors have loss at least y, the odds of the product dominate
the sum of that many copies of the odds of y. We start at two factors to
allow arbitrary coordinate permutations, with no invariance premise. -/
theorem odds_lower {s y : ℝ} (hs : 0 < s) (hy : y < 1)
    (n : ℕ) (hn : 2 ≤ n) :
    ∀ {ι : Type} [Fintype ι] {V : ι → Domain} {U : Domain},
    Fintype.card ι = n → U.Product V → (∀ i, y ≤ (V i).fraction s) →
    n * (y/(1-y)) ≤ U.fraction s/(1-U.fraction s) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro ι inst V U hc h hmin
    classical
    have hnt : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨i,j,hij⟩ := exists_pair_ne ι
    have hl (l : ι) : y/(1-y) ≤ (V l).fraction s/(1-(V l).fraction s) := by
      rw [div_le_div_iff₀ (sub_pos.mpr hy) (sub_pos.mpr (Tensor.fraction_lt (V l) hs.le))]
      linarith [hmin l]
    by_cases htwo : n = 2
    · have hsplit := Regroup.splits_of_two h hij (by omega)
      rw [htwo, Nat.cast_ofNat, two_mul]
      exact (add_le_add (hl i) (hl j)).trans (Tensor.odds hsplit hs)
    obtain ⟨A, hA, hsplit⟩ := Regroup.split_one h i (by omega)
    have hcard : Fintype.card {j // j ≠ i} = n-1 := by
      rw [Fintype.card_subtype_compl (· = i), Fintype.card_subtype_eq, hc]
    have hrest := ih (n-1) (by omega) (by omega) hcard hA (fun l => hmin l)
    have he : (n:ℝ) = ((n-1:ℕ):ℝ) + 1 := by exact_mod_cast (show n = n-1+1 by omega)
    rw [he, add_mul, one_mul]
    exact (add_le_add hrest (hl i)).trans (Tensor.odds hsplit hs)

variable {ι : Type} [Fintype ι] {V : ι → Domain} {U A B : Domain} {k : ℝ}

/-- Lower bound on the total dimension when no factor is a line. -/
theorem dimension_lower (h : U.Product V) (hv : ∀ i, 2 ≤ (V i).dim) :
    2 * Fintype.card ι ≤ U.dim := by
  rw [h.1]
  simpa [mul_comm] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hv i)

/-- Isolate a least-loss factor at the time of the full product. -/
theorem least_split (h : U.Product V) (hn : 3 ≤ Fintype.card ι)
    (hk : 0 < k) :
    ∃ (A : Domain) (i : ι), U.Splits A (V i) ∧
      let x := A.fraction (U.time k)
      let y := (V i).fraction (U.time k)
      ((Fintype.card ι - 1 : ℕ) : ℝ) * (y/(1-y)) ≤ x/(1-x) := by
  classical
  have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨i, _, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset ι)
    (fun i => (V i).fraction (U.time k)) Finset.univ_nonempty
  obtain ⟨A, hA, hsplit⟩ := Regroup.split_one h i (by omega)
  refine ⟨A, i, hsplit, odds_lower (U.time_pos hk) (Tensor.fraction_lt (V i) (U.time_pos hk).le)
    _ (by omega) ?_ hA (fun j => hmin j (Finset.mem_univ _))⟩
  rw [Fintype.card_subtype_compl (· = i), Fintype.card_subtype_eq]

/-- Section B6 with no line factors. -/
theorem many_large (bal : BalanceEstimate)
    (h : U.Product V) (hv : ∀ i, 2 ≤ (V i).dim) (hn : 16 ≤ Fintype.card ι)
    (hk : 0 < k) : U.fraction (U.time k)/1000 ≤ U.relative k := by
  obtain ⟨A, i, hsplit, ho⟩ := least_split h (by omega) hk
  have hs := U.time_pos hk
  have hd : (32:ℝ) ≤ U.dim := by
    exact_mod_cast (show 32 ≤ U.dim by have := dimension_lower h hv; omega)
  exact Selection.large (by exact_mod_cast (show 15 ≤ Fintype.card ι - 1 by omega))
    hd (A.fraction_positive hs).le (Tensor.fraction_lt A hs.le) ((V i).fraction_positive hs).le
    (Tensor.fraction_lt (V i) hs.le) ho (Tensor.subadditive hsplit hs) (bal hsplit (hv i) hk)

/-- The auxiliary estimate before reattaching the single line factor. -/
theorem many_near (bal : BalanceEstimate)
    (h : U.Product V) (hv : ∀ i, 2 ≤ (V i).dim) (hn : 15 ≤ Fintype.card ι)
    (hk : 0 < k) : -0.065 * U.loss (U.time k) ≤ U.deficit k := by
  obtain ⟨A, i, hsplit, ho⟩ := least_split h (by omega) hk
  have hs := U.time_pos hk
  have hd : (30:ℝ) ≤ U.dim := by
    exact_mod_cast (show 30 ≤ U.dim by have := dimension_lower h hv; omega)
  have hh := Selection.near (by exact_mod_cast (show 14 ≤ Fintype.card ι - 1 by omega))
    hd (A.fraction_positive hs).le (Tensor.fraction_lt A hs.le) ((V i).fraction_positive hs).le
    (Tensor.fraction_lt (V i) hs.le) ho (product_lower hsplit hs) (bal hsplit (hv i) hk)
  unfold fraction relative at hh
  rw [← mul_div_assoc, div_le_div_iff_of_pos_right U.size_pos] at hh
  exact hh

end Stacks.Domain
