-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.BoxBounds

@[expose] public noncomputable section

open Drum Set MeasureTheory Filter Topology
open scoped ENNReal

namespace Stacks.Boxes

variable {p n : ℕ} {ι : Type} [Fintype ι] {K : Set (Euc p)} {O S : ι → Set (Euc p)}

/-- Assign each point of a compact base to its first covering set. -/
theorem assign {O : Fin n → Set (Euc p)} (hk : IsCompact K) (ho : ∀ i, IsOpen (O i))
    (hu : K ⊆ ⋃ i, O i) :
    ∃ S : Fin n → Set (Euc p), (∀ i, MeasurableSet (S i)) ∧
      (∀ i, S i ⊆ O i) ∧ Pairwise (fun i j => Disjoint (S i) (S j)) ∧ ⋃ i, S i = K := by
  classical
  let T := fun i => K ∩ O i
  have hm (i) : MeasurableSet (T i) := hk.measurableSet.inter (ho i).measurableSet
  refine ⟨disjointed T,?_,fun i => (disjointed_subset T i).trans inter_subset_right,
    disjoint_disjointed _,?_⟩
  · intro i
    rw [disjointed_eq_inter_compl]
    exact (hm i).inter (MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => (hm j).compl)
  rw [iUnion_disjointed]
  exact le_antisymm (iUnion_subset fun _ => inter_subset_left)
    (fun x hx => by
      obtain ⟨i,hi⟩ := mem_iUnion.mp (hu hx)
      exact mem_iUnion.mpr ⟨i,hx,hi⟩)

/-- A finite list of disjoint compact sets has disjoint open neighborhoods. -/
theorem separate (hs : ∀ i, IsCompact (S i))
    (hd : Pairwise fun i j => Disjoint (S i) (S j)) :
    ∃ W : ι → Set (Euc p), (∀ i, IsOpen (W i)) ∧ (∀ i, S i ⊆ W i) ∧
      Pairwise fun i j => Disjoint (W i) (W j) := by
  have h : (univ : Set ι).PairwiseDisjoint (fun i => 𝓝ˢ (S i)) :=
    fun i _ j _ hne => disjoint_nhdsSet_nhdsSet (hs i).isClosed (hs j).isClosed (hd hne)
  obtain ⟨W,hW,hsep⟩ := h.exists_mem_filter_basis finite_univ (fun _ => Filter.basis_sets _)
  refine ⟨fun i => interior (W i), fun _ => isOpen_interior,
    fun i => subset_interior_iff_mem_nhdsSet.mpr (hW i), ?_⟩
  exact fun i j hij => (hsep (mem_univ i) (mem_univ j) hij).mono interior_subset interior_subset

theorem inside {S : Set (Euc p)} (hm : MeasurableSet S) (hb : Bornology.IsBounded S)
    {ε : ℝ} (he : 0 < ε) :
    ∃ K ⊆ S, IsCompact K ∧ vol S - ε ≤ vol K := by
  by_cases h : 0 ≤ vol S - ε
  · obtain ⟨K,hk,hc,hv⟩ := hm.exists_lt_isCompact_of_ne_top hb.measure_lt_top.ne
      ((ENNReal.ofReal_lt_iff_lt_toReal h hb.measure_lt_top.ne).mpr (sub_lt_self _ he))
    exact ⟨K,hk,hc,((ENNReal.ofReal_lt_iff_lt_toReal h hc.measure_lt_top.ne).mp hv).le⟩
  exact ⟨∅,empty_subset _,isCompact_empty,(le_of_not_ge h).trans ENNReal.toReal_nonneg⟩

theorem outside {S : Set (Euc p)} (hb : Bornology.IsBounded S)
    {ε : ℝ} (he : 0 < ε) :
    ∃ K ⊇ S, IsOpen K ∧ volume K < ⊤ ∧ vol K ≤ vol S + ε := by
  have hn : 0 ≤ vol S := ENNReal.toReal_nonneg
  have hl : volume S < ENNReal.ofReal (vol S + ε) := by
    rw [← ENNReal.ofReal_toReal hb.measure_lt_top.ne]
    exact ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr (lt_add_of_pos_right _ he)
  obtain ⟨K,hk,ho,h⟩ := S.exists_isOpen_lt_of_lt _ hl
  exact ⟨K,hk,ho,h.trans ENNReal.ofReal_lt_top,(ENNReal.toReal_mono
    ENNReal.ofReal_ne_top h.le).trans_eq (ENNReal.toReal_ofReal (by positivity))⟩

theorem approximate_inside (ho : ∀ i, IsOpen (O i)) (hb : ∀ i, Bornology.IsBounded (O i))
    (hs : ∀ i, MeasurableSet (S i)) (hso : ∀ i, S i ⊆ O i)
    (hd : Pairwise fun i j => Disjoint (S i) (S j))
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {a : ℝ} (ha : a < ∑ i, w i * vol (S i)) :
    ∃ V : ι → Set (Euc p), (∀ i, IsOpen (V i)) ∧ (∀ i, V i ⊆ O i) ∧
      Pairwise (fun i j => Disjoint (V i) (V j)) ∧ a < ∑ i, w i * vol (V i) := by
  have hn := Finset.sum_nonneg (s := Finset.univ) (fun i _ => hw i)
  let ε := ((∑ i, w i * vol (S i)) - a) / ((∑ i, w i) + 1)
  have he : 0 < ε := div_pos (sub_pos.mpr ha) (by positivity)
  choose K hK hc hv using fun i => inside (hs i) ((hb i).subset (hso i)) he
  obtain ⟨W,hW,hsW,hdW⟩ := separate hc (fun i j hij => (hd hij).mono (hK i) (hK j))
  refine ⟨fun i => W i ∩ O i,fun i => (hW i).inter (ho i),fun _ => inter_subset_right,
    fun i j hij => (hdW hij).mono inter_subset_left inter_subset_left,?_⟩
  have heq : ε * ((∑ i, w i) + 1) = (∑ i, w i * vol (S i)) - a :=
    div_mul_cancel₀ _ (by positivity)
  have lower : a < ∑ i, w i * (vol (S i) - ε) := by
    simp_rw [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul]
    linarith
  exact lower.trans_le (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    ((hv i).trans (measureReal_mono (subset_inter (hsW i) ((hK i).trans (hso i)))
      ((hb i).subset inter_subset_right).measure_lt_top.ne)) (hw i))

theorem approximate_outside (ho : ∀ i, IsOpen (O i)) (hb : ∀ i, Bornology.IsBounded (O i))
    (hso : ∀ i, S i ⊆ O i) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    {b : ℝ} (hb' : ∑ i, w i * vol (S i) < b) :
    ∃ V : ι → Set (Euc p), (∀ i, IsOpen (V i)) ∧ (∀ i, V i ⊆ O i) ∧
      (∀ i, S i ⊆ V i) ∧ ∑ i, w i * vol (V i) < b := by
  have hn := Finset.sum_nonneg (s := Finset.univ) (fun i _ => hw i)
  let ε := (b - ∑ i, w i * vol (S i)) / ((∑ i, w i) + 1)
  have he : 0 < ε := div_pos (sub_pos.mpr hb') (by positivity)
  choose W hW hoW hf hv using fun i => outside ((hb i).subset (hso i)) he
  refine ⟨fun i => W i ∩ O i,fun i => (hoW i).inter (ho i),fun _ => inter_subset_right,
    fun i => subset_inter (hW i) (hso i),?_⟩
  have heq : ε * ((∑ i, w i) + 1) = b - ∑ i, w i * vol (S i) :=
    div_mul_cancel₀ _ (by positivity)
  have upper : ∑ i, w i * (vol (S i) + ε) < b := by
    simp_rw [mul_add,Finset.sum_add_distrib,← Finset.sum_mul]
    linarith
  exact lt_of_le_of_lt (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    ((measureReal_mono inter_subset_left (hf i).ne).trans (hv i)) (hw i)) upper

end Stacks.Boxes
