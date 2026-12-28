-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.StretchHalf

@[expose] public section

noncomputable section
namespace Stacks.Stretch

open Drum MeasureTheory Filter Set Topology
open scoped ContDiff ENNReal
open Classical

variable {m d : ℕ} {U W : Domain m} {k : ℝ}

def Bound (d : ℕ) (U : Domain m) : Prop :=
  ∀ r : ℝ, 0 < r → sectionSum 1 U r ≤ phase d U r

def Contact (d : ℕ) (U : Domain m) (k : ℝ) : Prop :=
  sectionSum 1 U k = phase d U k

theorem height_eq (U : Domain m) (r : ℝ) (i : ℕ) :
    height U r i = √(r^2 - dirichletEig0 U i) := by
  unfold height
  rcases le_total 0 (r^2 - dirichletEig0 U i) with h | h
  · rw [max_eq_left h]
  · rw [max_eq_right h, Real.sqrt_zero, Real.sqrt_eq_zero_of_nonpos h]

theorem finite_sum (hu : IsBoundedPosOpen U) (S : Finset ℕ)
    (hs : ∀ i ∉ S, k^2 ≤ dirichletEig0 U i) :
    sectionSum 1 U k = c 1 * ∑ i ∈ S, √(k^2 - dirichletEig0 U i) := by
  have hne := (nonempty_of_measure_ne_zero hu.2.2.ne').ne_empty
  rw [sectionSum, Nat.cast_one, rieszMean, ite_eq_right hne, tsum_eq_sum (s := S)]
  · congr 1
    apply Finset.sum_congr rfl
    intros i _
    rw [← Real.sqrt_eq_rpow]
    exact height_eq U k i
  · intro i hi
    rw [← Real.sqrt_eq_rpow, max_eq_right (sub_nonpos.mpr (hs i hi)), Real.sqrt_zero]

theorem section_le (dis : Discrete m) (hu : IsBoundedPosOpen U) (S : Finset ℕ) :
    c 1 * (∑ i ∈ S, √(k^2 - dirichletEig0 U i)) ≤ sectionSum 1 U k := by
  let T := S ∪ (dis U hu (k^2)).toFinset
  rw [finite_sum hu T (fun i hi => le_of_not_gt fun ht =>
    hi (Finset.mem_union_right _ (Finite.mem_toFinset _ |>.mpr ht.le)))]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      (fun _ _ _ => Real.sqrt_nonneg _)) (c_pos 1).le

/-- Testing at k+t² makes a possible threshold contribution dominate a
linear function of t, while the classical term has derivative zero. -/
theorem Contact.no_threshold (hc : Contact d U k) (hb : Bound d U)
    (hu : IsBoundedPosOpen U) (hk : 0 < k) (dis : Discrete m) (i : ℕ) :
    dirichletEig0 U i ≠ k^2 := by
  intro hi
  let S := (dis U hu (k^2)).toFinset
  have hS : ∀ l, l ∈ S ↔ dirichletEig0 U l ≤ k^2 := fun _ => Finite.mem_toFinset _
  have him := (hS i).mpr hi.le
  let a := c 1 * √(2*k)
  have ha : 0 < a := mul_pos (c_pos 1) (by positivity)
  have hmax : IsLocalMax (fun t : ℝ => a*t - phase d U (k+t^2)) 0 := by
    apply Eventually.of_forall
    intro t
    let r := k + t^2
    have hl : sectionSum 1 U k + a*t ≤ sectionSum 1 U r := by
      rw [finite_sum hu S (fun l hl => le_of_not_gt fun h => hl ((hS l).mpr h.le))]
      refine le_trans ?_ (section_le (k := r) dis hu S)
      rw [← S.add_sum_erase _ him, ← S.add_sum_erase (fun j =>
        √(r^2 - dirichletEig0 U j)) him, hi, sub_self, Real.sqrt_zero, zero_add]
      have hr : k^2 ≤ r^2 := by
        unfold r
        nlinarith [mul_nonneg hk.le (sq_nonneg t), sq_nonneg (t^2)]
      have hs := Finset.sum_le_sum (s := S.erase i) fun l _ =>
        Real.sqrt_le_sqrt (sub_le_sub_right hr (dirichletEig0 U l))
      have he : √(2*k)*t ≤ √(r^2-k^2) := by
        by_cases ht : 0 ≤ t
        · rw [Real.le_sqrt (by positivity) (sub_nonneg.mpr hr), mul_pow,
            Real.sq_sqrt (by positivity)]
          unfold r
          nlinarith [sq_nonneg (t^2)]
        · exact (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) (le_of_not_ge ht)).trans
            (Real.sqrt_nonneg _)
      unfold a
      rw [mul_assoc (c 1), ← mul_add, add_comm _ (√(2*k)*t)]
      exact mul_le_mul_of_nonneg_left (add_le_add he hs) (c_pos _).le
    have hh := hl.trans (hb r (by unfold r; positivity))
    rw [show sectionSum 1 U k = _ from hc] at hh
    simp only [mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero]
    unfold r at hh
    linarith
  have hd := ((((hasDerivAt_id' (0 : ℝ)).fun_pow 2).const_add k).fun_pow d).const_mul
    (c d * vol U)
  have hz := hmax.hasDerivAt_eq_zero (((hasDerivAt_id' (0 : ℝ)).const_mul a).sub hd)
  simp at hz
  exact ha.ne' hz

def slopeTerm (U : Domain m) (k : ℝ) (i : ℕ) :=
  2 * k / (2 * √(k^2 - dirichletEig0 U i))

/-- Differentiation at contact, in frequency coordinates. -/
theorem Contact.derivative (hc : Contact d U k) (hb : Bound d U)
    (hu : IsBoundedPosOpen U) (hk : 0 < k) (dis : Discrete m)
    {S : Finset ℕ} (hs : ∀ i, i ∈ S ↔ dirichletEig0 U i < k^2) :
    c 1 * (∑ i ∈ S, slopeTerm U k i) = c d * vol U * (d * k^(d-1)) := by
  have hmax : IsLocalMax (fun r : ℝ =>
      c 1 * (∑ i ∈ S, √(r^2 - dirichletEig0 U i)) - phase d U r) k := by
    filter_upwards [lt_mem_nhds hk] with r hr
    have he : sectionSum 1 U k = _ :=
      finite_sum hu S (fun i hi => le_of_not_gt (mt (hs i).mpr hi))
    rw [← he, show sectionSum 1 U k = _ from hc, sub_self]
    exact sub_nonpos.mpr ((section_le dis hu S).trans (hb r hr))
  have hs' : HasDerivAt (fun r : ℝ => ∑ i ∈ S, √(r^2 - dirichletEig0 U i))
      (∑ i ∈ S, slopeTerm U k i) k := by
    apply HasDerivAt.fun_sum
    intro i hi
    have hpos := sub_pos.mpr ((hs i).mp hi)
    simpa [slopeTerm] using (((hasDerivAt_id' k).fun_pow 2).sub_const
      (dirichletEig0 U i)).sqrt hpos.ne'
  have hd := ((hasDerivAt_id' k).fun_pow d).const_mul (c d * vol U)
  simpa only [mul_one, sub_eq_zero] using
    hmax.hasDerivAt_eq_zero ((hs'.const_mul (c 1)).sub hd)

/-- A proper enlargement with the same active set cannot also be a contact.
This handles the strictness step even when the supporting face has positive area. -/
theorem Contact.enlargement (hc : Contact d U k) (hb : Bound d U) (hw : Bound d W)
    (hu : IsBoundedPosOpen U) (hW : IsBoundedPosOpen W) (hk : 0 < k)
    (dis : Discrete m) {S : Finset ℕ}
    (hs : ∀ i, i ∈ S ↔ dirichletEig0 U i < k^2)
    (ht : ∀ i, i ∈ S ↔ dirichletEig0 W i < k^2)
    (hv : vol U ≤ vol W) (he : ∀ i ∈ S, dirichletEig0 W i ≤ dirichletEig0 U i)
    (hlt : ∃ i ∈ S, dirichletEig0 W i < dirichletEig0 U i) : ¬ Contact d W k := by
  intro hh
  have hsum : ∑ i ∈ S, slopeTerm W k i < ∑ i ∈ S, slopeTerm U k i := by
    apply Finset.sum_lt_sum
    · intro i hi
      exact div_le_div_of_nonneg_left (by positivity)
        (mul_pos (by norm_num) (Real.sqrt_pos.mpr (sub_pos.mpr ((hs i).mp hi))))
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (sub_le_sub_left (he i hi) _)) (by norm_num))
    · obtain ⟨i, hi, h⟩ := hlt
      exact ⟨i, hi, div_lt_div_of_pos_left (by positivity)
        (mul_pos (by norm_num) (Real.sqrt_pos.mpr (sub_pos.mpr ((hs i).mp hi))))
        (mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (sub_nonneg.mpr ((hs i).mp hi).le)
          (sub_lt_sub_left h _)) (by norm_num))⟩
  have he' := mul_lt_mul_of_pos_left hsum (c_pos 1)
  rw [hc.derivative hb hu hk dis hs, hh.derivative hw hW hk dis ht] at he'
  exact he'.not_ge (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hv (c_pos _).le) (by positivity))

end Stacks.Stretch
end
