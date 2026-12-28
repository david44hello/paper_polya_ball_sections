-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Chord

@[expose] public section
noncomputable section

open MeasureTheory Filter Real
open scoped RealInnerProductSpace

namespace Stacks.WeightFacts

open Drum Drum.ChordAverage Stacks.Chord

/-- Rotate the displacement to the first axis to use integrability in chord coordinates. -/
theorem chordKernel_integrable {n : ℕ} (hn : 1 ≤ n) (m : ChordAverage.Part) (z : Euc n) :
    Integrable (ChordAverage.kernel m z) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  let w : Euc (k + 1) := EuclideanSpace.single 0 ‖z‖
  let R := (ℝ ∙ (w - z))ᗮ.reflection
  have hw : R w = z := Submodule.reflection_sub (by simp [w])
  have hi : Integrable (ChordAverage.kernel m w) :=
    (join_preserving.integrable_comp_emb join_embedding).mp (split_integrable m ‖z‖ k)
  apply (R.measurePreserving.integrable_comp_emb R.toHomeomorph.measurableEmbedding).mp
  rw [← hw]
  simpa only [Function.comp_def, ChordAverage.kernel, ← map_add, R.norm_map] using! hi

theorem f_integrable {n : ℕ} (hn : 1 ≤ n) : Integrable (f (n := n)) :=
  chordKernel_integrable hn .mass 0

theorem zeroKernel_integrable {n : ℕ} (hn : 1 ≤ n) (z : Euc n) :
    Integrable (zeroKernel z) :=
  (f_integrable hn).indicator (measurableSet_lt measurable_const (by fun_prop))

/-- Away from the translated sphere the indicator is locally constant in the displacement. -/
theorem zeroKernel_continuousAt_ae {n : ℕ} (hn : 1 ≤ n) (z : Euc n) :
    ∀ᵐ p : Euc n ∂volume, ContinuousAt (fun y => zeroKernel y p) z := by
  letI : NeZero n := ⟨by omega⟩
  have hoff : ∀ᵐ p : Euc n ∂volume, ‖p + z‖ ≠ 1 := by
    rw [ae_iff]
    refine measure_mono_null ?_ (Measure.addHaar_sphere volume (-z) 1)
    intro p hp
    rw [Metric.mem_sphere, dist_eq_norm, sub_neg_eq_add]
    exact not_not.mp hp
  filter_upwards [hoff] with p hp
  have hc : ContinuousAt (fun y => ‖p + y‖) z := by fun_prop
  rcases lt_or_gt_of_ne hp with h | h
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [hc.eventually_lt continuousAt_const h] with y hy
    exact (Set.indicator_of_notMem (not_lt.mpr hy.le) f).symm
  · refine (continuousAt_const (y := f p)).congr ?_
    filter_upwards [continuousAt_const.eventually_lt hc h] with y hy
    exact (Set.indicator_of_mem hy f).symm

/-- The mass on the translated exterior varies continuously by domination by `f`. -/
theorem zero_cont {n : ℕ} (hn : 1 ≤ n) : Continuous (Stacks.Chord.Izero (n := n)) := by
  rw [show Izero (n := n) = fun z => ∫ p, zeroKernel z p from funext Izero_eq,
    continuous_iff_continuousAt]
  intro z
  refine continuousAt_of_dominated (F := zeroKernel) ?_ ?_ (f_integrable hn)
    (zeroKernel_continuousAt_ae hn z)
  · exact Eventually.of_forall fun y => (zeroKernel_integrable hn y).aestronglyMeasurable
  · refine Eventually.of_forall fun y => ae_of_all _ fun p => ?_
    exact (norm_indicator_le_norm_self f p).trans_eq
      (Real.norm_of_nonneg (Real.sqrt_nonneg _))

/-- On the translated exterior the inside kernel equals the mass, since the shifted
square root vanishes. Elsewhere the inside kernel is nonnegative. -/
theorem zeroKernel_le_inside {n : ℕ} (z : Euc n) :
    zeroKernel z ≤ ChordAverage.kernel .inside z := by
  refine Set.indicator_le' ?_ (fun p _ => kernel_nonneg .inside z p)
  intro p hp
  have hshift : 1 - ‖p + z‖ ^ 2 < 0 := (norm_sq_gt _).mpr hp
  apply le_of_eq
  rw [f, ChordAverage.kernel, value]
  by_cases h : 0 < 1 - ‖p‖ ^ 2
  · rw [if_pos h, diff, Real.sqrt_eq_zero_of_nonpos hshift.le, zero_sub, neg_sq,
      abs_of_pos h, sq (Real.sqrt _), mul_self_div_self]
  · rw [if_neg h, Real.sqrt_eq_zero_of_nonpos (le_of_not_gt h)]

theorem zero_le_minus {n : ℕ} (hn : 1 ≤ n) (z : Drum.Euc n) :
    Stacks.Chord.Izero z ≤ Drum.ceMinus z := by
  rw [Izero_eq, ← total_inside, total]
  exact integral_mono (zeroKernel_integrable hn z) (chordKernel_integrable hn .inside z)
    (zeroKernel_le_inside z)

end Stacks.WeightFacts
end
