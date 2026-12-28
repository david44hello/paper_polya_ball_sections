-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Matrix

namespace Stacks.Odd


variable {L : ℕ}

/-- The strict step in the one-sided integral. -/
def step (x y : ℝ) : ℝ := if y < x then 1 else 0

def middle (x y : Fin L → ℝ) : Matrix (Fin L) (Fin L) ℝ :=
  of fun i j => step (x i) (y j)

/-- Equality on the upper side of each gap is allowed for this step convention. -/
def Staircase (x y : Fin L → ℝ) : Prop :=
  ∀ i j, y j < x i ↔ j ≤ i

theorem det_middle_one {x y : Fin L → ℝ} (h : Staircase x y) :
    (middle x y).det = 1 := by
  have ht : (middle x y).IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    simp [middle, step, h i j, hij]
  rw [det_of_isLowerTriangular _ ht]
  simp [middle, step, h _ _]

/-- Nonzero determinant forces the positive row lengths to form a strictly
increasing list in `1, …, L`, hence fixes every entry. -/
theorem staircase_of_det_ne_zero {x y : Fin L → ℝ} (hx : Monotone x) (hy : Monotone y)
    (hd : (middle x y).det ≠ 0) : Staircase x y := by
  let c (i : Fin L) := (Finset.univ.filter fun j => y j < x i).card
  have hc (i j : Fin L) : y j < x i ↔ j.val < c i :=
    (Tuple.lt_card_lt_iff_apply_lt_of_monotone hy).symm
  have hp (i : Fin L) : 0 < c i := by
    by_contra! h
    apply hd
    apply det_eq_zero_of_row_eq_zero i
    intro j
    simp [middle, step, hc, show ¬ j.val < c i by omega]
  have hs : StrictMono c := by
    intro i j hij
    refine lt_of_le_of_ne (Finset.card_le_card ?_) ?_
    · intro k hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ k,
        ((Finset.mem_filter.mp hk).2).trans_le (hx hij.le)⟩
    intro he
    apply hd
    apply det_zero_of_row_eq hij.ne
    funext k
    simp [middle, step, hc, he]
  let d : Fin L → Fin L := fun i => ⟨c i - 1, by
    have hu : c i ≤ L := (Finset.card_filter_le _ _).trans_eq (Finset.card_fin L)
    have := hp i
    omega⟩
  have hd' : StrictMono d := by
    intro i j hij
    change c i - 1 < c j - 1
    have := hs hij
    have := hp i
    omega
  intro i j
  have he : c i - 1 = i.val := congrArg Fin.val (congrFun hd'.eq_id i)
  rw [hc, Fin.le_def]
  have := hp i
  omega

open Classical in
theorem det_middle {x y : Fin L → ℝ} (hx : Monotone x) (hy : Monotone y) :
    (middle x y).det = if Staircase x y then 1 else 0 := by
  split
  · exact det_middle_one ‹_›
  · by_contra hd
    exact ‹¬ Staircase x y› (staircase_of_det_ne_zero hx hy hd)

theorem det_middle_nonneg {x y : Fin L → ℝ} (hx : Monotone x) (hy : Monotone y) :
    0 ≤ (middle x y).det := by
  rw [det_middle hx hy]
  split <;> norm_num

/-- The strict open region used for positivity. -/
def Interlaces (x y : Fin L → ℝ) : Prop :=
  (∀ i, y i < x i) ∧ ∀ i j, i < j → x i < y j

theorem Interlaces.strictMono {x y : Fin L → ℝ} (h : Interlaces x y) :
    StrictMono x ∧ StrictMono y :=
  ⟨fun i j hij => (h.2 i j hij).trans (h.1 j), fun i j hij => (h.1 i).trans (h.2 i j hij)⟩

theorem Interlaces.staircase {x y : Fin L → ℝ} (h : Interlaces x y) : Staircase x y := by
  intro i j
  exact ⟨fun hj => le_of_not_gt (fun hij => (h.2 i j hij).not_gt hj),
    fun hj => (h.1 j).trans_le (h.strictMono.1.monotone hj)⟩

/-- Sorting preserves the absolute determinant. Thus the bound also
holds when the nodes are unsorted or repeated. -/
theorem norm_det_middle_le (x y : Fin L → ℝ) : ‖(middle x y).det‖ ≤ 1 := by
  have hs := det_middle (Tuple.monotone_sort x) (Tuple.monotone_sort y)
  have h : |(middle (x ∘ Tuple.sort x) (y ∘ Tuple.sort y)).det| ≤ 1 := by
    rw [hs]
    split <;> norm_num
  change |(((middle x y).submatrix (Tuple.sort x) id).submatrix id (Tuple.sort y)).det| ≤ 1 at h
  rwa [det_permute', det_permute, abs_mul, abs_mul, abs_unit_intCast, abs_unit_intCast,
    one_mul, one_mul, ← Real.norm_eq_abs] at h

theorem measurable_det_middle (L : ℕ) :
    Measurable (fun z : (Fin L → ℝ) × (Fin L → ℝ) => (middle z.1 z.2).det) := by
  simp only [det_apply', middle, of_apply, step]
  apply Finset.measurable_fun_sum
  intro σ _
  refine measurable_const.mul (Finset.measurable_fun_prod _ ?_)
  exact fun i _ => Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop))
    measurable_const measurable_const

end Stacks.Odd

end
