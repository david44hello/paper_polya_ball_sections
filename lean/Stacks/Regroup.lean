-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.RegroupVolume

@[expose] public section

noncomputable section
namespace Stacks.Regroup

variable {ι α β : Type} [Fintype ι] [Fintype α] [Fintype β]
variable {U A B : Domain} {V : ι → Domain}

/-- A uniform lower bound on factor dimensions scales with the number of factors. -/
theorem product_dim_ge (h : U.Product V) {m : ℕ} (hm : ∀ i, m ≤ (V i).dim) :
    Fintype.card ι * m ≤ U.dim := by
  rw [h.1]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hm i)

/-- Relabelling factors changes only the indexing of the coordinates. -/
theorem product_reindex (h : U.Product V) (f : α ≃ ι) :
    U.Product (fun i => V (f i)) := by
  obtain ⟨_, e, he⟩ := h
  let g := e.trans (Equiv.sigmaCongrLeft (β := fun i => Fin (V i).dim) f).symm
  refine ⟨?_, g, fun z => (he z).trans f.forall_congr_right.symm⟩
  simpa only [Fintype.card_fin, Fintype.card_sigma] using Fintype.card_congr g

/-- Group the factors according to a partition expressed as a bijection of labels.
Each block may itself be represented with any permutation of its coordinates. -/
theorem product_of_products {κ : α → Type} [∀ i, Fintype (κ i)] {W : α → Domain}
    (h : U.Product V) (f : (Σ i, κ i) ≃ ι)
    (hW : ∀ i, (W i).Product (fun j => V (f ⟨i, j⟩))) :
    U.Product W := by
  obtain ⟨_, e, he⟩ := product_reindex h f
  choose g hg using fun i => (hW i).2
  let a := Equiv.sigmaAssoc (fun i (j : κ i) => Fin (V (f ⟨i, j⟩)).dim)
  let b := (e.trans a).trans (Equiv.sigmaCongrRight g).symm
  refine ⟨?_, b, ?_⟩
  · simpa only [Fintype.card_fin, Fintype.card_sigma] using Fintype.card_congr b
  intro z
  rw [he, Sigma.forall]
  refine forall_congr' fun i => ?_
  rw [hg]
  simp only [b, Equiv.symm_trans_apply, Equiv.symm_symm,
    Equiv.sigmaCongrRight_apply, Equiv.apply_symm_apply]
  rfl

/-- Every partition into nonempty blocks can be realized by actual admissible domains. -/
theorem exists_regroup {κ : α → Type} [∀ i, Fintype (κ i)] [∀ i, Nonempty (κ i)]
    (h : U.Product V) (f : (Σ i, κ i) ≃ ι) :
    ∃ W : α → Domain, U.Product W ∧ ∀ i, (W i).Product (fun j => V (f ⟨i, j⟩)) := by
  choose W hW using fun i => exists_product (fun j : κ i => V (f ⟨i, j⟩))
  exact ⟨W, product_of_products h f hW, hW⟩

/-- Group factors by a surjective assignment of their labels to blocks. -/
theorem regroup_fibers (h : U.Product V) (f : ι → α) [∀ a, Fintype {i // f i = a}]
    (hf : Function.Surjective f) :
    ∃ W : α → Domain, U.Product W ∧
      ∀ a, (W a).Product (fun i : {i // f i = a} => V i) := by
  have : ∀ a, Nonempty {i // f i = a} := fun a => nonempty_subtype.mpr (hf a)
  exact exists_regroup h (Equiv.sigmaFiberEquiv f)

/-- Split a product into two prescribed subproducts. The bijection specifies which
original label belongs to each side, even when two domains coincide. -/
theorem splits_of_products (h : U.Product V) (f : α ⊕ β ≃ ι)
    (hA : A.Product (fun i => V (f (.inl i))))
    (hB : B.Product (fun j => V (f (.inr j)))) : U.Splits A B := by
  obtain ⟨_, e, he⟩ := product_reindex h f
  obtain ⟨_, eA, heA⟩ := hA
  obtain ⟨_, eB, heB⟩ := hB
  let a := Equiv.sumSigmaDistrib (fun i => Fin (V (f i)).dim)
  let b := (e.trans a).trans (Equiv.sumCongr eA eB).symm
  refine ⟨?_, b, ?_⟩
  · simpa only [Fintype.card_fin, Fintype.card_sum] using Fintype.card_congr b
  intro z
  rw [he, Sum.forall, heA, heB]
  simp only [b, Equiv.symm_trans_apply, Equiv.symm_symm,
    Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.apply_symm_apply]
  rfl

/-- Split along a predicate on the labels, retaining both indexed subproducts. -/
theorem split_partition (h : U.Product V) (p : ι → Prop)
    [Fintype {i // p i}] [Fintype {i // ¬p i}]
    (hp : ∃ i, p i) (hn : ∃ i, ¬p i) :
    ∃ A B : Domain, A.Product (fun i : {i // p i} => V i) ∧
      B.Product (fun i : {i // ¬p i} => V i) ∧ U.Splits A B := by
  classical
  have : Nonempty {i // p i} := nonempty_subtype.mpr hp
  have : Nonempty {i // ¬p i} := nonempty_subtype.mpr hn
  obtain ⟨A, hA⟩ := exists_product (fun i : {i // p i} => V i)
  obtain ⟨B, hB⟩ := exists_product (fun i : {i // ¬p i} => V i)
  exact ⟨A, B, hA, hB, splits_of_products h (Equiv.sumCompl p) hA hB⟩

/-- A block with exactly one label can use the original factor verbatim. -/
theorem product_singleton [Subsingleton ι] (V : ι → Domain) (i : ι) : (V i).Product V := by
  let : Unique ι := ⟨⟨i⟩, fun _ => Subsingleton.elim _ _⟩
  refine ⟨(Fintype.sum_unique (fun j => (V j).dim)).symm,
    (Equiv.uniqueSigma (fun j => Fin (V j).dim)).symm, ?_⟩
  intro z
  constructor
  · intro hz j
    obtain rfl := Subsingleton.elim i j
    exact hz
  · exact fun hz => hz i

open Classical

/-- A prescribed product over the other labels splits off the chosen factor. -/
theorem split_one_of_product (h : U.Product V) (i : ι) [Fintype {j // j ≠ i}]
    (hA : A.Product (fun j : {j // j ≠ i} => V j)) : U.Splits A (V i) := by
  have hi := product_singleton (fun j : {j // j = i} => V j) ⟨i, rfl⟩
  exact splits_symm (splits_of_products h (Equiv.sumCompl (· = i)) hi hA)

/-- Isolate one factor using the caller's enumeration of the remaining labels. -/
theorem split_one_fintype (h : U.Product V) (i : ι) [Fintype {j // j ≠ i}]
    (hc : 2 ≤ Fintype.card ι) :
    ∃ A : Domain, A.Product (fun j : {j // j ≠ i} => V j) ∧ U.Splits A (V i) := by
  have : Nonempty {j // j ≠ i} := by
    apply Fintype.card_pos_iff.mp
    rw [Fintype.card_subtype_compl (· = i), Fintype.card_subtype_eq]
    exact Nat.sub_pos_of_lt hc
  obtain ⟨A, hA⟩ := exists_product (fun j : {j // j ≠ i} => V j)
  exact ⟨A, hA, split_one_of_product h i hA⟩

/-- Isolate any one factor, with no decidability assumption on the labels. -/
theorem split_one (h : U.Product V) (i : ι) (hc : 2 ≤ Fintype.card ι) :
    ∃ A : Domain, A.Product (fun j : {j // j ≠ i} => V j) ∧ U.Splits A (V i) :=
  split_one_fintype h i hc

/-- With just two labels the splitting uses the original two domains in the chosen order. -/
theorem splits_of_two (h : U.Product V) {i j : ι} (hij : i ≠ j)
    (hc : Fintype.card ι ≤ 2) : U.Splits (V i) (V j) := by
  have : Subsingleton {k // k ≠ i} := by
    apply Fintype.card_le_one_iff_subsingleton.mp
    rw [Fintype.card_subtype_compl (· = i), Fintype.card_subtype_eq]
    omega
  have hj := product_singleton (fun k : {k // k ≠ i} => V k) ⟨j, hij.symm⟩
  exact splits_symm (split_one_of_product h i hj)

/-- Place the chosen pair first, keeping both the pair and the complement indexed. -/
theorem split_pair_product (h : U.Product V) {i j : ι}
    [Fintype {k // k = i ∨ k = j}] [Fintype {k // k ≠ i ∧ k ≠ j}] (hij : i ≠ j)
    (hc : 3 ≤ Fintype.card ι) :
    ∃ C A : Domain, U.Splits C A ∧ C.Splits (V i) (V j) ∧
      C.Product (fun k : {k // k = i ∨ k = j} => V k) ∧
      A.Product (fun k : {k // k ≠ i ∧ k ≠ j} => V k) := by
  let p := fun k => k = i ∨ k = j
  have hp : Fintype.card (Subtype p) ≤ 2 := by
    simpa only [Fintype.card_subtype_eq] using Fintype.card_subtype_or (· = i) (· = j)
  have hn : ∃ k, ¬p k := by
    apply nonempty_subtype.mp
    apply Fintype.card_pos_iff.mp
    rw [Fintype.card_subtype_compl p]
    exact Nat.sub_pos_of_lt (lt_of_le_of_lt hp hc)
  obtain ⟨C, A, hC, hA, hU⟩ := split_partition h p ⟨i, Or.inl rfl⟩ hn
  let a : Subtype p := ⟨i, Or.inl rfl⟩
  let b : Subtype p := ⟨j, Or.inr rfl⟩
  have hab : a ≠ b := fun he => hij (congrArg Subtype.val he)
  refine ⟨C, A, hU, splits_of_two hC hab hp, hC, ?_⟩
  let f : {k // k ≠ i ∧ k ≠ j} ≃ {k // ¬p k} :=
    Equiv.subtypeEquivRight fun _ => not_or.symm
  exact product_reindex hA f

/-- Split off two chosen factors as the first block. In particular this applies
to any two line factors, without assumptions on the other dimensions. -/
theorem split_pair (h : U.Product V) {i j : ι} (hij : i ≠ j) (hc : 3 ≤ Fintype.card ι) :
    ∃ C A : Domain, U.Splits C A ∧ C.Splits (V i) (V j) := by
  obtain ⟨C, A, hU, hC, _⟩ := split_pair_product h hij hc
  exact ⟨C, A, hU, hC⟩

end Stacks.Regroup
end
