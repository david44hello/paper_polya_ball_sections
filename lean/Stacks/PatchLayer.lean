-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PatchScale

@[expose] public noncomputable section

open Drum MeasureTheory Filter Set Metric Topology
open scoped ContDiff Pointwise

namespace Stacks.Stretch

variable {d : ℕ} {D : Set (Euc d)} {f : Euc d → ℝ}

/-- Width t along the vector v bounds the volume, by packing translates with
increments t v into a common ball. This argument also works on disconnected sets. -/
theorem stack (hD : Bornology.IsBounded D) (v : Euc d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Set (Euc d)), S ⊆ D → MeasurableSet S →
      ∀ t : ℝ, 0 < t → (∀ a ∈ S, ∀ b ∈ S, ∀ u : ℝ, t ≤ u → b-a ≠ u • v) →
        vol S ≤ C * t := by
  obtain ⟨R,hR⟩ := hD.subset_closedBall 0
  let T := closedBall (0 : Euc d) (‖v‖ + R)
  refine ⟨vol T, ENNReal.toReal_nonneg, fun S hS hm t ht hw => ?_⟩
  let m := ⌊t⁻¹⌋₊ + 1
  let shift := fun j : ℕ => (j * t) • v
  let U := fun j => shift j +ᵥ S
  have sub : (⋃ j ∈ Finset.range m, U j) ⊆ T := by
    refine iUnion₂_subset fun j hj => ?_
    rintro _ ⟨z,hz,rfl⟩
    have hj' : (j : ℝ) ≤ t⁻¹ :=
      (Nat.cast_le.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).trans
        (Nat.floor_le (inv_pos.mpr ht).le)
    have hp : ‖shift j‖ ≤ ‖v‖ := by
      unfold shift
      rw [norm_smul,Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_left (norm_nonneg _) ((mul_le_mul_of_nonneg_right hj' ht.le).trans_eq
        (inv_mul_cancel₀ ht.ne'))
    rw [mem_closedBall,dist_zero_right]
    exact (norm_add_le (shift j) z).trans
      (add_le_add hp (mem_closedBall_zero_iff.mp (hR (hS hz))))
  have dj (i j : ℕ) (hij : i < j) : Disjoint (U i) (U j) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨b,hb,rfl⟩ ⟨a,ha,he⟩
    have hl : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    refine hw a ha b hb ((j - (i:ℝ)) * t) (by nlinarith) ?_
    change (j * t) • v + a = (i * t) • v + b at he
    rw [sub_mul, sub_smul]
    exact sub_eq_sub_iff_add_eq_add.mpr (by simpa [add_comm,add_left_comm,add_assoc] using he.symm)
  have hpair : (Finset.range m : Set ℕ).PairwiseDisjoint U := by
    intro i _ j _ hn
    rcases lt_or_gt_of_ne hn with h | h
    · exact dj i j h
    · exact (dj j i h).symm
  have hle : volume.real (⋃ j ∈ Finset.range m, U j) ≤ vol T :=
    measureReal_mono sub isBounded_closedBall.measure_lt_top.ne
  rw [measureReal_biUnion_finset hpair (fun j _ => hm.const_vadd _)
    (fun j _ => by unfold U; rw [measure_vadd]; exact (hD.subset hS).measure_lt_top.ne)] at hle
  simp only [U,measureReal_def,measure_vadd,Finset.sum_const,Finset.card_range,
    nsmul_eq_mul] at hle
  have hgt : t⁻¹ ≤ (m : ℝ) := by
    unfold m
    rw [Nat.cast_add,Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  rw [mul_comm,← inv_mul_le_iff₀ ht]
  exact (mul_le_mul_of_nonneg_right hgt ENNReal.toReal_nonneg).trans hle

def strip (D : Set (Euc d)) (f : Euc d → ℝ) (t : ℝ) := {x ∈ D | f x ≤ t}

theorem strip_measurable (ho : IsOpen D) (hf : Defines D f) (t : ℝ) :
    MeasurableSet (strip D f t) :=
  ho.measurableSet.inter (isClosed_le hf.1.continuous continuous_const).measurableSet

theorem strip_bound_local (hd : IsBoundedPosOpen D) (hf : Defines D f)
    {z : Euc d} (hz : z ∈ closure D) :
    ∃ (V : Set (Euc d)) (C : ℝ), IsOpen V ∧ z ∈ V ∧ 0 ≤ C ∧
      ∀ t : ℝ, 0 < t → vol (strip D f t ∩ V) ≤ C * t := by
  by_cases hi : z ∈ D
  · have hp : 0 < f z := by rw [hf.2.1] at hi; exact hi
    refine ⟨{x | f z / 2 < f x},vol D / (f z/2),isOpen_lt continuous_const hf.1.continuous,
      half_lt_self hp,div_nonneg (vol_pos hd).le (half_pos hp).le, fun t ht => ?_⟩
    by_cases h : f z / 2 ≤ t
    · have sub : strip D f t ∩ {x | f z / 2 < f x} ⊆ D := fun _ hx => hx.1.1
      exact (measureReal_mono sub hd.2.1.measure_lt_top.ne).trans
        ((div_mul_cancel₀ (vol D) (half_pos hp).ne').symm.le.trans
          (mul_le_mul_of_nonneg_left h (div_nonneg (vol_pos hd).le (half_pos hp).le)))
    have he : strip D f t ∩ {x | f z / 2 < f x} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ hx => h (hx.2.le.trans hx.1.2)
    rw [he,vol,measure_empty,ENNReal.toReal_zero]
    exact mul_nonneg (div_nonneg (vol_pos hd).le (half_pos hp).le) ht.le
  have hw := hf.2.2 z ⟨hz,fun h => hi (interior_subset h)⟩
  obtain ⟨w,hw⟩ := DFunLike.ne_iff.mp hw
  change fderiv ℝ f z w ≠ 0 at hw
  let v := (4 / fderiv ℝ f z w) • w
  have hv : fderiv ℝ f z v = 4 := by rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hw]
  let c := 1 / (1 + ‖v‖)
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨T,hT,app⟩ := (hf.1.hasStrictFDerivAt (x := z) (by simp)).approximates_deriv_on_nhds
    (c := ⟨c,hc.le⟩) (.inr hc)
  obtain ⟨V,hV,ho,hz⟩ := _root_.mem_nhds_iff.mp hT
  obtain ⟨C,hC,h⟩ := stack hd.2.1 v
  refine ⟨V,C,ho,hz,hC,fun t ht => h (strip D f t ∩ V) (fun _ hx => hx.1.1)
    ((strip_measurable hd.1 hf t).inter ho.measurableSet) t ht ?_⟩
  intro a ha b hb u hu he
  have h₁ := app b (hV hb.2) a (hV ha.2)
  have hp := ht.trans_le hu
  rw [he,map_smul,hv,smul_eq_mul,Real.norm_eq_abs,norm_smul,Real.norm_of_nonneg hp.le] at h₁
  have h₂ : c * (u * ‖v‖) ≤ u := by
    unfold c
    rw [one_div,inv_mul_le_iff₀ (by positivity)]
    linarith
  have h₃ : 0 ≤ f a := side hf (subset_closure ha.1.1)
  exact absurd ((neg_le_abs _).trans (h₁.trans h₂)) (by linarith [hb.1.2])

/-- A linear volume bound for the positive-side strip, with no coarea formula. -/
theorem strip_bound (hd : IsBoundedPosOpen D) (hf : Defines D f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → vol (strip D f t) ≤ C * t := by
  classical
  choose V C ho hz hp h using fun z : closure D => strip_bound_local hd hf z.property
  obtain ⟨s,hs⟩ := hd.2.1.isCompact_closure.elim_finite_subcover V ho
    (fun z hz' => mem_iUnion.mpr ⟨⟨z,hz'⟩, hz _⟩)
  refine ⟨∑ z ∈ s, C z, Finset.sum_nonneg fun z _ => hp z, fun t ht => ?_⟩
  let U := fun z => strip D f t ∩ V z
  have sub : strip D f t ⊆ ⋃ z ∈ s, U z := by
    intro x hx
    obtain ⟨z,hz,hx'⟩ := mem_iUnion₂.mp (hs (subset_closure hx.1))
    exact mem_iUnion₂.mpr ⟨z,hz,hx,hx'⟩
  have bnd : (⋃ z ∈ s, U z) ⊆ D := iUnion₂_subset fun _ _ _ hx => hx.1.1
  rw [Finset.sum_mul]
  exact (measureReal_mono sub (hd.2.1.subset bnd).measure_lt_top.ne).trans
    ((measureReal_biUnion_finset_le (μ := volume) s U).trans (Finset.sum_le_sum fun z _ => h z t ht))

end Stacks.Stretch
