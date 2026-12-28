-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.Means
public import Drum.Proofs.Scale
public import Stacks.Residual
public import Stacks.RegroupVolume
public import Stacks.SeparationExpansion

/-!
# Spectral separation on coordinate products

We use the companion's single-domain construction of real modes from the
min–max values. Slicing a smooth test in each block and expanding twice
gives the product Parseval identities. Products of smooth approximants
converge in the shifted form norm to the actual products of modes. Each
product attains its individual coefficient bound, yielding the weak
equation by variation. Completeness also proves smooth tensor density.

The squared overlaps with any min–max basis on the product have unit row
and column sums and vanish across unequal levels. This proves equality
of multiplicities, the indexing equivalence and the closed count formula.
-/

@[expose] public section

open Drum Drum.Projection Drum.UpperTrial MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

noncomputable section
namespace Stacks.Separation

variable {U A B : Domain}

namespace CoreExpansion

variable {ι : Type} {r : ι → ℝ} {z : ι → H U.dim} (h : CoreExpansion U r z)
include h

/-- The change of basis has no entries joining unequal eigenvalues. -/
theorem overlap {b : ℕ → H U.dim} (hb : Modes U.carrier b) (i : ι) (j : ℕ)
    (hne : r i ≠ dirichletEig0 U.carrier j) :
    ⟪low (z i), low (b j)⟫ = 0 := by
  have he := (spectral hb j).2 _ (h.mem i)
  rw [real_inner_comm (z i), real_inner_comm (low (z i)), h.eigen _ _ (hb.mem j)] at he
  exact (mul_eq_zero.mp (show (r i - dirichletEig0 U.carrier j) *
    ⟪low (z i), low (b j)⟫ = 0 by linarith only [he])).resolve_left (sub_ne_zero.mpr hne)

/-- Compare the multiplicities for any spectral selection with finitely
many indices. Sum the squared change-of-basis entries in both orders. -/
theorem card_eq (P : ℝ → Prop) (s : Finset ι) (t : Finset ℕ)
    (hs : ∀ i, i ∈ s ↔ P (r i))
    (ht : ∀ j, j ∈ t ↔ P (dirichletEig0 U.carrier j)) :
    s.card = t.card := by
  classical
  obtain ⟨b, hb⟩ := makeModes U.hd U.good
  let M := fun i j => ⟪low (z i), low (b j)⟫ ^ 2
  have row (i) (hi : i ∈ s) : ∑ j ∈ t, M i j = 1 := by
    have he : HasSum (M i) 1 := by
      have hh := (UpperTrial.parseval U.hd U.good hb (h.mem i)).1
      rw [h.unit, one_pow] at hh
      apply hh.congr_fun
      intro j
      unfold M
      rw [real_inner_comm (low (b j))]
    rw [← he.tsum_eq]
    refine (tsum_eq_sum fun j hj => ?_).symm
    have hn : r i ≠ dirichletEig0 U.carrier j :=
      fun heq => hj ((ht j).mpr (heq ▸ (hs i).mp hi))
    unfold M
    rw [h.overlap hb i j hn, zero_pow (by decide)]
  have col (j) (hj : j ∈ t) : ∑ i ∈ s, M i j = 1 := by
    have he := (h.parseval (hb.mem j)).1
    rw [hb.unit] at he
    rw [← he.tsum_eq]
    refine (tsum_eq_sum fun i hi => ?_).symm
    have hn : r i ≠ dirichletEig0 U.carrier j :=
      fun heq => hi ((hs i).mpr (heq.symm ▸ (ht j).mp hj))
    unfold M
    rw [h.overlap hb i j hn, zero_pow (by decide)]
  have he : (s.card : ℝ) = t.card := by
    calc
      (s.card : ℝ) = ∑ i ∈ s, ∑ j ∈ t, M i j := by
        rw [Finset.sum_congr rfl row]
        simp
      _ = ∑ j ∈ t, ∑ i ∈ s, M i j := Finset.sum_comm
      _ = t.card := by
        rw [Finset.sum_congr rfl col]
        simp
  exact_mod_cast he

end CoreExpansion

/-- The factor modes as a fully diagonalizing system for the product. -/
theorem product_modes (c : Chart U A B) :
    ∃ (a : ℕ → H A.dim) (f : ℕ → Euc A.dim → ℝ) (b : ℕ → H B.dim)
        (g : ℕ → Euc B.dim → ℝ) (z : ℕ × ℕ → H U.dim),
      RealModes A.carrier a f ∧ RealModes B.carrier b g ∧
      (∀ p, Represents U.carrier (z p) (c.modes f g p)) ∧
      CoreExpansion U (level A B) z := by
  obtain ⟨a, f, ha⟩ := makeRealModes A.hd A.good
  obtain ⟨b, g, hb⟩ := makeRealModes B.hd B.good
  obtain ⟨z, hz, hx, _⟩ := c.product_expansion ha hb
  exact ⟨a, f, b, g, z, ha, hb, hz, hx⟩

theorem product_card (h : U.Splits A B) (P : ℝ → Prop) (s : Finset (ℕ × ℕ)) (t : Finset ℕ)
    (hs : ∀ p, p ∈ s ↔ P (level A B p))
    (ht : ∀ j, j ∈ t ↔ P (dirichletEig0 U.carrier j)) :
    s.card = t.card := by
  obtain ⟨c⟩ := chart_of_splits h
  obtain ⟨_, _, _, _, _, _, _, _, hz⟩ := product_modes c
  exact hz.card_eq P s t hs ht

/-- Zero-based form of the closed count characterization. -/
theorem mem_count (D : Domain) (E : ℝ) (j : ℕ) :
    j ∈ Finset.range (dirichletCount D.carrier E) ↔ dirichletEig0 D.carrier j ≤ E := by
  rw [Finset.mem_range, ← Nat.succ_le_iff, le_dirichletCount_iff_eig_le D.hd D.good
    (Nat.succ_pos j), dirichletEig, Nat.succ_sub_one]

/-- Order pairs by the second factor, retaining every index at the closed
cutoff on the first factor. This finite set does not use the spectrum of U. -/
def pairs (A B : Domain) (E : ℝ) : Finset (ℕ × ℕ) :=
  ((B.active E).sigma (fun j => Finset.range (dirichletCount A.carrier (B.leftOver E j)))).map
    (Equiv.sigmaEquivProd ℕ ℕ).toEmbedding

theorem mem_pairs (A B : Domain) (E : ℝ) (p : ℕ × ℕ) :
    p ∈ pairs A B E ↔ level A B p ≤ E := by
  rw [pairs, Finset.mem_map_equiv, Finset.mem_sigma]
  change p.1 ∈ B.active E ∧ p.2 ∈ Finset.range (dirichletCount A.carrier (B.leftOver E p.1)) ↔ _
  rw [B.mem_active, mem_count, Domain.leftOver, le_sub_iff_add_le, level]
  exact ⟨And.right, fun h => ⟨lt_of_lt_of_le
    (lt_add_of_pos_left _ (eigenvalue_pos A.hd A.good _)) h, h⟩⟩

theorem card_pairs (A B : Domain) (E : ℝ) :
    (pairs A B E).card = ∑ j ∈ B.active E, dirichletCount A.carrier (B.leftOver E j) := by
  simp only [pairs, Finset.card_map, Finset.card_sigma, Finset.card_range]

/-- At each exact eigenvalue the number of pairs, including coincident
sums, agrees with its multiplicity in the min–max spectrum. -/
theorem multiplicity (h : U.Splits A B) (E : ℝ) :
    ((pairs A B E).filter (fun p => level A B p = E)).card =
      ((Finset.range (dirichletCount U.carrier E)).filter
        (fun j => dirichletEig0 U.carrier j = E)).card := by
  apply product_card h (fun x => x = E)
  · intro p
    rw [Finset.mem_filter, mem_pairs]
    exact ⟨And.right, fun he => ⟨he.le, he⟩⟩
  · intro j
    rw [Finset.mem_filter, mem_count]
    exact ⟨And.right, fun he => ⟨he.le, he⟩⟩

/-- The full min–max sequence is a reindexing of the pairwise sums.
The equivalence may choose any order within each repeated eigenvalue. -/
theorem enumeration (h : U.Splits A B) :
    ∃ e : (ℕ × ℕ) ≃ ℕ, ∀ p, dirichletEig0 U.carrier (e p) = level A B p := by
  have hf (E : ℝ) : Nonempty
      ({p // level A B p = E} ≃ {j // dirichletEig0 U.carrier j = E}) := by
    let F := Finset.equivOfCardEq (multiplicity h E)
    refine ⟨(Equiv.subtypeEquivRight ?_).trans (F.trans (Equiv.subtypeEquivRight ?_))⟩
    · intro p
      rw [Finset.mem_filter, mem_pairs]
      exact ⟨fun he => ⟨he.le, he⟩, And.right⟩
    · intro j
      rw [Finset.mem_filter, mem_count]
      exact ⟨And.right, fun he => ⟨he.le, he⟩⟩
  let e := fun E => (hf E).some
  refine ⟨(Equiv.sigmaFiberEquiv (level A B)).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv (dirichletEig0 U.carrier))), ?_⟩
  exact fun p => (e (level A B p) ⟨p, rfl⟩).property

/-- Closed count at every real energy. The strict outer cutoff follows
from positivity on the first factor, including at spectral ties. -/
theorem count (h : U.Splits A B) (E : ℝ) :
    dirichletCount U.carrier E =
      ∑ j ∈ B.active E, dirichletCount A.carrier (B.leftOver E j) := by
  have he := product_card h (fun x => x ≤ E) _ _ (mem_pairs A B E) (mem_count U E)
  rw [Finset.card_range, card_pairs] at he
  exact he.symm

/-- Spectral separation and volume factorization for a coordinate product. -/
theorem separated (h : U.Splits A B) : U.Separated A B := by
  refine ⟨h, Regroup.splits_size h, fun E _ => ?_⟩
  rw [count h, Nat.cast_sum]

end Stacks.Separation
end
