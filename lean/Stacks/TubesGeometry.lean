-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.TubesAxes
public import Stacks.StretchConverse
public import Stacks.RegroupVolume
public import Drum.Proofs.IntervalGrid

@[expose] public section

noncomputable section
namespace Stacks.Tubes

open Drum MeasureTheory Set Stretch
open scoped ContDiff ENNReal RealInnerProductSpace

variable {d m : ℕ}

/-- Coordinates compatible with both the real height and the product spectrum. -/
def join (hd : 2 ≤ d) : (Euc (d-1) × ℝ) ≃L[ℝ] Euc d :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z => WithLp.toLp 2 fun i => Sum.elim (fun _ => z.2) z.1 (order hd i)
      invFun := fun x => (WithLp.toLp 2 fun j => x ((order hd).symm (.inr j)), x (pole hd))
      left_inv := by
        intro z
        ext j <;> simp [pole]
      right_inv := by
        intro x
        ext i
        obtain ⟨s, rfl⟩ := (order hd).symm.surjective i
        cases s with
        | inl j => fin_cases j; simp [pole]
        | inr j => simp
      map_add' := by
        intro x y
        ext i
        cases h : order hd i <;> simp [h]
      map_smul' := by
        intro c x
        ext i
        cases h : order hd i <;> simp [h] }

theorem mem_tube (hd : 2 ≤ d) (x : Euc d) (U : Set (Euc (d-1))) (r : ℝ) :
    x ∈ tube (join hd) U r ↔ (join hd).symm x ∈ U ×ˢ Ioo (-r) r := by
  rw [tube, ContinuousLinearEquiv.image_eq_preimage_symm]
  rfl

theorem stretch_join (hd : 2 ≤ d) {L : ℝ} (hL : 1 ≤ L) (x : Euc (d-1)) (t : ℝ) :
    stretch (pole hd) L (join hd (x,t)) = join hd (x,L*t) := by
  apply (join hd).symm.injective
  rw [ContinuousLinearEquiv.symm_apply_apply]
  have h := (join hd).symm_apply_apply (x,t)
  apply Prod.ext
  · ext j
    change stretch _ _ _ ((order hd).symm (.inr j)) = _
    have hn : (order hd).symm (.inr j) ≠ pole hd := by simp [pole]
    rw [stretch_apply, gain, ite_eq_right hn, one_mul]
    exact congrArg (fun z : Euc (d-1) × ℝ => z.1 j) h
  · change stretch _ _ _ (pole hd) = L*t
    rw [stretch_apply, gain, ite_eq_left rfl, max_eq_right hL]
    exact congrArg (fun z : Euc (d-1) × ℝ => L*z.2) h

theorem stretch_tube (hd : 2 ≤ d) (U : Set (Euc (d-1))) (r : ℝ) {L : ℝ} (hL : 1 ≤ L) :
    stretch (pole hd) L '' tube (join hd) U r = tube (join hd) U (L*r) := by
  have hpos : 0 < L := zero_lt_one.trans_le hL
  apply Subset.antisymm
  · rintro _ ⟨_, ⟨⟨x,t⟩, ⟨hx, ht⟩, rfl⟩, rfl⟩
    rw [stretch_join hd hL]
    refine ⟨(x,L*t), ⟨hx, ?_⟩, rfl⟩
    change L*t ∈ Ioo (-(L*r)) (L*r)
    apply abs_lt.mp
    rw [abs_mul, abs_of_pos hpos]
    exact mul_lt_mul_of_pos_left (abs_lt.mpr ht) hpos
  · rintro _ ⟨⟨x,t⟩, ⟨hx, ht⟩, rfl⟩
    refine ⟨_, ⟨(x,t/L), ⟨hx, ?_⟩, rfl⟩, ?_⟩
    · change t/L ∈ Ioo (-r) r
      apply abs_lt.mp
      rw [abs_div, abs_of_pos hpos, div_lt_iff₀ hpos, mul_comm]
      exact abs_lt.mpr ht
    · rw [stretch_join hd hL, mul_div_cancel₀ _ hpos.ne']

def line (r : ℝ) : Set (Euc 1) := {x | x 0 ∈ Ioo (-r) r}

theorem line_ball (r : ℝ) : line r = Metric.ball 0 r := by
  ext x
  have he : ‖x‖ = |x 0| := by
    change ‖x‖ = ‖IntervalGrid.axis.symm x‖
    rw [LinearIsometryEquiv.norm_map]
  simp [line, Metric.mem_ball, he, abs_lt]

theorem line_good {r : ℝ} (hr : 0 < r) : IsBoundedPosOpen (line r) := by
  rw [line_ball]
  exact ⟨Metric.isOpen_ball, Metric.isBounded_ball, Metric.measure_ball_pos _ _ hr⟩

theorem line_vol {r : ℝ} (hr : 0 < r) : vol (line r) = 2*r := by
  have he : IntervalGrid.axis ⁻¹' line r = Ioo (-r) r := by
    ext x
    simp [line, IntervalGrid.axis]
  unfold vol
  rw [← IntervalGrid.axis.measurePreserving.measure_preimage
    (line_good hr).1.measurableSet.nullMeasurableSet, he,
    Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]
  ring

theorem tube_good (hd : 2 ≤ d) {U : Set (Euc (d-1))} (hu : IsBoundedPosOpen U)
    {r : ℝ} (hr : 0 < r) : IsBoundedPosOpen (tube (join hd) U r) := by
  have ho := (join hd).isOpenMap _ (hu.1.prod (isOpen_Ioo (a := -r) (b := r)))
  have hb := hu.2.1.isCompact_closure.prod (isCompact_Icc (a := -r) (b := r))
  have hn := (nonempty_of_measure_ne_zero hu.2.2.ne').prod (nonempty_Ioo.mpr (neg_lt_self hr))
  exact ⟨ho, (hb.image (join hd).continuous).isBounded.subset
    (image_mono (prod_mono subset_closure Ioo_subset_Icc_self)), ho.measure_pos volume
      (hn.image _)⟩

def drum (hd : 1 ≤ d) {U : Set (Euc d)} (hu : IsBoundedPosOpen U) : Stacks.Domain :=
  ⟨d, hd, U, hu.isFiniteVolOpen⟩

theorem tube_splits (hd : 2 ≤ d) {U : Set (Euc (d-1))} (hu : IsBoundedPosOpen U)
    {r : ℝ} (hr : 0 < r) :
    (drum (by omega) (tube_good hd hu hr)).Splits
      (drum le_rfl (line_good hr)) (drum (by omega) hu) := by
  refine ⟨show d = 1 + (d-1) by omega, order hd, fun z => ?_⟩
  exact (mem_tube hd z U r).trans and_comm

theorem size (hd : 2 ≤ d) {U : Set (Euc (d-1))} (hu : IsBoundedPosOpen U) :
    vol (tube (join hd) U 1) = 2 * vol U ∧ Bornology.IsBounded (tube (join hd) U 1) := by
  refine ⟨?_, (tube_good hd hu one_pos).2.1⟩
  have h := Regroup.splits_size (tube_splits hd hu one_pos)
  simp only [Stacks.Domain.size, drum, line_vol one_pos, mul_one] at h
  exact h

end Stacks.Tubes
end
