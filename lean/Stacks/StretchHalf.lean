-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.StretchStable

@[expose] public section

noncomputable section
namespace Stacks.Stretch

open Drum MeasureTheory Filter Set Topology
open scoped ContDiff ENNReal
open Classical

variable {m d : ℕ} {U : Domain m} {k : ℝ}

def Polya (U : Domain m) : Prop :=
  ∀ r : ℝ, 0 < r → count U r ≤ phase m U r

/-- A purely Euclidean integral, independent of the domain and its spectrum. -/
def SliceConstant (m : ℕ) : Prop :=
  ∀ k : ℝ, 0 < k →
    c 1 * (∫ s in Ioo 0 k, c m * (√(k^2 - s^2))^m) = c (m + 1) * k ^ (m + 1)

def PositiveSpectrum (m : ℕ) : Prop :=
  ∀ U : Domain m, IsBoundedPosOpen U → ∀ i, 0 < dirichletEig0 U i

def height (U : Domain m) (k : ℝ) (i : ℕ) := √(max (k^2 - dirichletEig0 U i) 0)

theorem height_lt (hp : PositiveSpectrum m) (hu : IsBoundedPosOpen U)
    (hk : 0 < k) (i : ℕ) : height U k i < k := by
  rw [height, Real.sqrt_lt (le_max_right _ _) hk.le]
  exact max_lt (sub_lt_self _ (hp U hu i)) (by positivity)

def column (U : Domain m) (k : ℝ) (i : ℕ) :=
  (Ioc 0 (height U k i)).indicator (1 : ℝ → ℝ)

theorem column_int (U : Domain m) (k : ℝ) (i : ℕ) :
    Integrable (column U k i) ∧ (∫ s, column U k i s) = height U k i := by
  unfold column
  refine ⟨(integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const (by finiteness)), ?_⟩
  rw [integral_indicator_one measurableSet_Ioc, Real.volume_real_Ioc, sub_zero,
    height, max_eq_left (Real.sqrt_nonneg _)]

theorem sum_heights (hu : IsBoundedPosOpen U) {S : Finset ℕ}
    (hs : ∀ i, i ∈ S ↔ dirichletEig0 U i ≤ k^2) :
    rieszMean (1/2) U (k^2) = ∑ i ∈ S, height U k i := by
  have hne := (nonempty_of_measure_ne_zero hu.2.2.ne').ne_empty
  rw [rieszMean, ite_eq_right hne, tsum_eq_sum (s := S)]
  · simp only [height, Real.sqrt_eq_rpow]
  · intro i hi
    rw [← Real.sqrt_eq_rpow, max_eq_right (sub_nonpos.mpr (lt_of_not_ge (mt (hs i).mpr hi)).le),
      Real.sqrt_zero]

theorem column_count (hu : IsBoundedPosOpen U) (dis : Discrete m)
    {S : Finset ℕ} (hs : ∀ i, i ∈ S ↔ dirichletEig0 U i ≤ k^2)
    {s : ℝ} (hy : s ∈ Ioo 0 k) :
    ∑ i ∈ S, column U k i s = count U (√(k^2 - s^2)) := by
  have ha : 0 < k^2 - s^2 := by nlinarith [hy.1, hy.2]
  have hne := (nonempty_of_measure_ne_zero hu.2.2.ne').ne_empty
  rw [count, Real.sq_sqrt ha.le, dirichletCount, ite_eq_right hne,
    ncard_eq_toFinset_card _ (dis U hu _)]
  simp only [column, indicator_apply, Pi.one_apply]
  rw [Finset.sum_boole]
  congr 2
  ext i
  rw [Finset.mem_filter, hs, Finite.mem_toFinset]
  change dirichletEig0 U i ≤ k ^ 2 ∧ s ∈ Ioc 0 (height U k i) ↔ dirichletEig0 U i ≤ k^2 - s^2
  rw [mem_Ioc, height,
    Real.le_sqrt hy.1.le (le_max_right _ _), le_max_iff]
  constructor
  · rintro ⟨_, _, h | h⟩
    · linarith
    · nlinarith [hy.1]
  · intro h
    exact ⟨by nlinarith, hy.1, .inl (by linarith)⟩

/-- The count comparison becomes strict after integrating. Horizontal slices
avoid differentiating the singular square-root kernel. -/
theorem strict_half (hu : IsBoundedPosOpen U) (dis : Discrete m) (sp : PositiveSpectrum m)
    (sc : SliceConstant m) (hp : Polya U) (hk : 0 < k) :
    sectionSum 1 U k < phase (m+1) U k := by
  let S := (dis U hu (k^2)).toFinset
  have hs : ∀ i, i ∈ S ↔ dirichletEig0 U i ≤ k^2 := fun i => Finite.mem_toFinset _
  let f := fun s => ∑ i ∈ S, column U k i s
  let g := fun s : ℝ => c m * (√(k^2 - s^2))^m * vol U
  let G := (Ioo 0 k).indicator g
  have hf : Integrable f := integrable_finsetSum _ fun i _ => (column_int U k i).1
  have hg : Integrable G := by
    have hc : Continuous g := by unfold g; fun_prop
    exact (integrable_indicator_iff measurableSet_Ioo).mpr
      (hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
  have hz : ∀ s, (∀ i ∈ S, s ∉ Ioc 0 (height U k i)) → f s = 0 := by
    intro s h
    exact Finset.sum_eq_zero fun i hi => indicator_of_notMem (h i hi) _
  have hle : f ≤ᵐ[volume] G := by
    apply Eventually.of_forall
    intro s
    by_cases hy : s ∈ Ioo 0 k
    · rw [show f s = _ from column_count hu dis hs hy, show G s = g s from indicator_of_mem hy _]
      have ha : 0 < k^2 - s^2 := by nlinarith [hy.1, hy.2]
      simpa only [phase, g, mul_right_comm] using hp _ (Real.sqrt_pos.mpr ha)
    · rw [hz s (fun i _ hi => hy ⟨hi.1, hi.2.trans_lt (height_lt sp hu hk i)⟩)]
      exact le_of_eq (indicator_of_notMem hy g).symm
  have hlt : (∫ s, f s) < ∫ s, G s := by
    apply lt_of_le_of_ne (integral_mono_ae hf hg hle)
    intro he
    have hn := (integral_eq_iff_of_ae_le hf hg hle).mp he
    obtain ⟨b, hb, hb', hb''⟩ : ∃ b : ℝ, 0 ≤ b ∧ b < k ∧ ∀ i ∈ S, height U k i ≤ b := by
      by_cases hS : S.Nonempty
      · obtain ⟨i, hi, him⟩ := S.exists_max_image (height U k) hS
        exact ⟨_, Real.sqrt_nonneg _, height_lt sp hu hk i, him⟩
      · exact ⟨0, le_rfl, hk, fun i hi => (hS ⟨i, hi⟩).elim⟩
    have hne : 0 < volume (Ioo b k) := isOpen_Ioo.measure_pos _ (nonempty_Ioo.mpr hb')
    apply hne.ne'
    apply measure_mono_null _ (ae_iff.mp hn)
    intro s hy
    have hy' : s ∈ Ioo 0 k := ⟨hb.trans_lt hy.1, hy.2⟩
    have hpos : 0 < k^2 - s^2 := by nlinarith [hy'.1, hy'.2]
    change ¬ f s = G s
    rw [hz s (fun i hi hh => hy.1.not_ge (hh.2.trans (hb'' i hi))),
      show G s = g s from indicator_of_mem hy' _]
    exact (mul_pos (mul_pos (c_pos m) (pow_pos (Real.sqrt_pos.mpr hpos) _)) (vol_pos hu)).ne
  have heq : (∫ s, f s) = rieszMean (1/2) U (k^2) := by
    unfold f
    rw [integral_finsetSum _ (fun i _ => (column_int U k i).1), sum_heights hu hs]
    exact Finset.sum_congr rfl fun i _ => (column_int U k i).2
  have hG : c 1 * (∫ s, G s) = phase (m+1) U k := by
    unfold G g
    rw [integral_indicator measurableSet_Ioo, integral_mul_const, ← mul_assoc, sc _ hk]
    unfold phase
    ring
  rw [sectionSum, Nat.cast_one, ← heq, ← hG]
  exact mul_lt_mul_of_pos_left hlt (c_pos 1)

end Stacks.Stretch
end
