-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.OddOuter

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Matrix

namespace Stacks.Odd


abbrev lineMeasure (T : ℝ) := volume.restrict (Ioo 0 T)

abbrev boxMeasure (L : ℕ) (T : ℝ) := cube L (lineMeasure T)

variable {L : ℕ} {T : ℝ}

theorem box_ae (L : ℕ) (T : ℝ) :
    ∀ᵐ x ∂boxMeasure L T, ∀ i, x i ∈ Ioo 0 T := by
  refine ae_all_iff.mpr fun i => ?_
  exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin L => lineMeasure T) (i := i)).eventually
    (ae_restrict_mem measurableSet_Ioo)

theorem box_pos {lo hi : Fin L → ℝ} (h : ∀ i, 0 ≤ lo i ∧ lo i < hi i ∧ hi i ≤ T) :
    0 < boxMeasure L T (univ.pi fun i => Ioo (lo i) (hi i)) := by
  rw [boxMeasure, cube, Measure.pi_pi]
  refine pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => ?_)
  have hs : Ioo (lo i) (hi i) ⊆ Ioo 0 T := Ioo_subset_Ioo (h i).1 (h i).2.2
  rw [lineMeasure, Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr hs]
  exact (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr (h i).2.1)).ne'

/-- Two boxes on which the order of all the nodes is fixed. -/
theorem interlaced_boxes (L : ℕ) (hT : 0 < T) :
    ∃ X Y : Set (Fin L → ℝ), 0 < boxMeasure L T X ∧ 0 < boxMeasure L T Y ∧
      ∀ x ∈ X, ∀ y ∈ Y, 0 < density T x y := by
  let δ := T / (2 * L + 1 : ℝ)
  have hd : 0 < δ := by unfold δ; positivity
  have he : (2 * L + 1 : ℝ) * δ = T := by
    unfold δ
    field_simp
  let lo (i : Fin L) := (2 * (i : ℝ)) * δ
  let mid (i : Fin L) := lo i + δ
  let hi (i : Fin L) := mid i + δ
  have hlo (i) : 0 ≤ lo i := by unfold lo; positivity
  have hlm (i) : lo i < mid i := lt_add_of_pos_right _ hd
  have hmh (i) : mid i < hi i := lt_add_of_pos_right _ hd
  have hhi (i : Fin L) : hi i ≤ T := by
    have hi' : (i : ℝ) + 1 ≤ L := by exact_mod_cast i.isLt
    have hh := mul_le_mul_of_nonneg_right hi' hd.le
    unfold hi mid lo
    linarith
  have hsep (i j : Fin L) (hij : i < j) : hi i ≤ lo j := by
    have hij' : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hij
    have hh := mul_le_mul_of_nonneg_right hij' hd.le
    unfold hi mid lo
    linarith
  refine ⟨univ.pi (fun i => Ioo (mid i) (hi i)), univ.pi (fun i => Ioo (lo i) (mid i)),
    box_pos (fun i => ⟨(hlo i).trans (hlm i).le, hmh i, hhi i⟩),
    box_pos (fun i => ⟨hlo i, hlm i, (hmh i).le.trans (hhi i)⟩), ?_⟩
  intro x hx y hy
  have hX (i) : mid i < x i ∧ x i < hi i := hx i (mem_univ i)
  have hY (i) : lo i < y i ∧ y i < mid i := hy i (mem_univ i)
  exact density_pos ⟨fun i => (hY i).2.trans (hX i).1,
      fun i j hij => ((hX i).2.trans_le (hsep i j hij)).trans (hY j).1⟩
    (fun i => (hlo i).trans_lt (hY i).1) (fun i => (hX i).2.trans_le (hhi i))

theorem density_ae_nonneg {x : Fin L → ℝ} (hx : ∀ i, x i < T) :
    0 ≤ᵐ[boxMeasure L T] density T x :=
  (box_ae L T).mono fun _ hy => density_nonneg (fun i => (hy i).1) hx

/-- A positivity criterion adapted to iterated integrals. -/
theorem integral_density_pos (hT : 0 < T)
    (hinner : ∀ x : Fin L → ℝ, Integrable (density T x) (boxMeasure L T))
    (houter : Integrable (fun x => ∫ y, density T x y ∂boxMeasure L T) (boxMeasure L T)) :
    0 < ∫ x, ∫ y, density T x y ∂boxMeasure L T ∂boxMeasure L T := by
  obtain ⟨X, Y, hX, hY, h⟩ := interlaced_boxes L hT
  have hn : 0 ≤ᵐ[boxMeasure L T] fun x => ∫ y, density T x y ∂boxMeasure L T :=
    (box_ae L T).mono fun x hx => integral_nonneg_of_ae
      (density_ae_nonneg (fun i => (hx i).2))
  rw [integral_pos_iff_support_of_nonneg_ae hn houter]
  have hx : ∀ᵐ x ∂boxMeasure L T, ∀ i, x i < T :=
    (box_ae L T).mono fun _ h' i => (h' i).2
  refine hX.trans_le (measure_mono_ae ?_)
  filter_upwards [hx] with x hxt hxX
  apply ne_of_gt
  rw [integral_pos_iff_support_of_nonneg_ae (density_ae_nonneg hxt) (hinner x)]
  exact hY.trans_le (measure_mono fun y hy => (h x hxX y hy).ne')

end Stacks.Odd

end
