-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PatchSequence

@[expose] public noncomputable section

open Drum Set Metric MeasureTheory Filter Topology
open scoped ENNReal
open Classical

namespace Stacks.Stretch.Atlas
variable {d : ℕ} {x : ℕ → Test d} {U : Domain d} (A : Atlas x U)

def back (j : ℕ) (z : Euc d) := (A.motion j).e.symm ((x j).A.symm z)

def core (j : ℕ) (i : Fin (A.P j).n) :=
  Metric.ball ((A.grid j).inner i) (A.σ/8 * (A.grid j).frame.radius i)

theorem core_mem {j : ℕ} {i : Fin (A.P j).n} {z : Euc d} (hz : z ∈ A.core j i) :
    A.back j z ∈ U := by
  have he := ((A.grid j).inner_subset i hz).2.1
  rw [Test.D,(x j).A.image_eq_preimage_symm, ← (A.motion j).image,
    (A.motion j).e.image_eq_preimage_symm] at he
  exact he

/-- Discard the patch only when every point in the inner ball maps into the
exceptional neighborhood. A single good point suffices as a local origin. -/
def discarded (O : Set (Euc d)) (j : ℕ) (i : Fin (A.P j).n) :=
  ∀ z ∈ A.core j i, A.back j z ∈ O

theorem exceptional_volume (j : ℕ) (s : Finset (Fin (A.P j).n))
    (O : Set (Euc d)) (ho : IsOpen O) (hf : volume O < ⊤)
    (h : ∀ i ∈ s, A.discarded O j i) :
    vol ((A.grid j).union s) ≤ |(x j).A.toContinuousLinearMap.det| * (2 * vol O) := by
  let V := (A.motion j).e '' (U ∩ O)
  have hsub : (x j).A '' V ⊆ (x j).D :=
    image_mono ((image_mono inter_subset_left).trans_eq (A.motion j).image)
  have hs : (A.grid j).union s ⊆ (x j).A '' V := by
    unfold V
    rw [(x j).A.image_eq_preimage_symm, (A.motion j).e.image_eq_preimage_symm]
    exact iUnion₂_subset fun i hi z hz => ⟨A.core_mem (i := i) hz,h i hi z hz⟩
  refine (measureReal_mono hs ((x j).domain.2.1.subset hsub).measure_lt_top.ne).trans ?_
  change vol ((x j).A.toContinuousLinearMap '' V) ≤ _
  rw [Bounded.vol_image]
  have hu := A.limit.smooth.1
  exact mul_le_mul_of_nonneg_left (((A.motion j).volume_bound
    (hu.1.measurableSet.inter ho.measurableSet) (hu.2.1.subset inter_subset_left)).trans
      (mul_le_mul_of_nonneg_left (measureReal_mono inter_subset_right hf.ne)
        (by norm_num))) (abs_nonneg _)

theorem discarded_cost {δ ε : ℝ} (hd : 0 < δ) (he : 0 < ε) (j : ℕ)
    {O : Set (Euc d)} (ho : IsOpen O) (hf : volume O < ⊤)
    (hv : vol O ≤ fraction d A.σ * (δ * ε) * (vol U / 4)) :
    (∑ i, if δ ≤ (A.P j).scale i ∧ A.discarded O j i then (A.P j).cost i else 0) ≤ ε := by
  rw [← Finset.sum_filter]
  let s := Finset.univ.filter fun i => δ ≤ (A.P j).scale i ∧ A.discarded O j i
  have hs (i) (hi : i ∈ s) : δ ≤ (A.P j).scale i ∧ A.discarded O j i := by
    simpa [s] using hi
  refine (A.grid j).exceptional s hd (fun i h => (hs i h).1) ?_
  refine (A.exceptional_volume j s O ho hf (fun i h => (hs i h).2)).trans ?_
  have hp := fraction_pos d A.size.pos
  have h : 2 * vol O ≤ fraction d A.σ * (δ * ε) * vol (x j).U := by
    linarith [mul_le_mul_of_nonneg_left (A.mass j)
      (mul_pos hp (mul_pos hd he)).le]
  change _ ≤ _ * vol ((x j).A.toContinuousLinearMap '' (x j).U)
  rw [Bounded.vol_image]
  exact (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans_eq (by ring)

theorem avoid {Z : Set (Euc d)} (hz : volume Z = 0) :
    ∃ O : ℝ → Set (Euc d), (∀ τ, 0 < τ → IsOpen (O τ) ∧ Z ⊆ O τ) ∧
      ∀ δ ε : ℝ, 0 < δ → 0 < ε → ∃ τ : ℝ, 0 < τ ∧ ∀ j,
        (∑ i, if δ ≤ (A.P j).scale i ∧ A.discarded (O τ) j i then (A.P j).cost i else 0) ≤ ε := by
  have hh (τ : ℝ) : ∃ O : Set (Euc d), 0 < τ →
      Z ⊆ O ∧ IsOpen O ∧ volume O < ENNReal.ofReal τ := by
    by_cases h : 0 < τ
    · obtain ⟨O,hz,ho,hv⟩ := Z.exists_isOpen_lt_of_lt (μ := volume) (ENNReal.ofReal τ)
        (by rw [hz]; exact ENNReal.ofReal_pos.mpr h)
      exact ⟨O,fun _ => ⟨hz,ho,hv⟩⟩
    · exact ⟨∅,fun ht => (h ht).elim⟩
  choose O hO using hh
  refine ⟨O,fun τ ht => ⟨(hO τ ht).2.1,(hO τ ht).1⟩,fun δ ε hd he => ?_⟩
  let τ := fraction d A.σ * (δ * ε) * (vol U / 4)
  have hp := fraction_pos d A.size.pos
  have hv := vol_pos A.limit.smooth.1
  have ht : 0 < τ := by unfold τ; positivity
  obtain ⟨_,ho,h⟩ := hO τ ht
  exact ⟨τ,ht,fun j => A.discarded_cost hd he j ho (h.trans ENNReal.ofReal_lt_top)
    ((ENNReal.toReal_mono ENNReal.ofReal_ne_top h.le).trans_eq (ENNReal.toReal_ofReal ht.le))⟩

end Stacks.Stretch.Atlas
