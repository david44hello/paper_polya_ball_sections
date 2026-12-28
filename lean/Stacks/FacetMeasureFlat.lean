-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Stacks.FacetArea
public import Drum.Analysis
public import Stacks.SlabsDiameter

@[expose] public noncomputable section

namespace Stacks.Polytope.Facet
open Drum MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal

variable {d M : ℕ}

/-! Diameter normalization for Euclidean Hausdorff measure. The lower bound
is the one in SlabsDiameter. For the upper bound we use the Besicovitch
cover by arbitrarily small closed balls with almost optimal total volume. -/

open Metric

private theorem ball_cost_le (hd : 0 < d) (x : Euc d) {r : ℝ} (hr : 0 < r) :
    Slabs.factor d * ediam (closedBall x r) ^ (d : ℝ) ≤ volume (closedBall x r) := by
  let : NeZero d := ⟨hd.ne'⟩
  rw [Measure.addHaar_closedBall_eq_addHaar_ball, Measure.addHaar_ball_center,
    ENNReal.rpow_natCast]
  have hv := Slabs.ball_volume hd (2 * r) (by positivity)
  rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat] at hv
  rw [hv]
  exact mul_le_mul_right (pow_le_pow_left₀ bot_le ediam_closedBall_le d) _

private theorem normalized_le_volume (hd : 0 < d) (S : Set (Euc d)) :
    Slabs.factor d * μH[(d : ℝ)] S ≤ volume S := by
  simp only [Measure.hausdorffMeasure, ← OuterMeasure.coe_mkMetric, OuterMeasure.mkMetric,
    OuterMeasure.mkMetric', OuterMeasure.iSup_apply, ENNReal.mul_iSup]
  refine iSup₂_le fun ρ hρ => ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨a, _, ha, haρ⟩ := ENNReal.lt_iff_exists_real_btwn.mp hρ
  have ha' : 0 < a := ENNReal.ofReal_pos.mp ha
  have hf : ∀ x ∈ S, ∀ δ > 0, (Ioo (0 : ℝ) (a / 2) ∩ Ioo 0 δ).Nonempty := by
    intro _ _ δ hδ
    obtain ⟨r, hr, hr'⟩ := exists_between (lt_min (half_pos ha') hδ)
    exact ⟨r, ⟨hr, (lt_min_iff.mp hr').1⟩, hr, (lt_min_iff.mp hr').2⟩
  obtain ⟨t, r, ht, _, hr, hcov, hsum⟩ :=
    Besicovitch.exists_closedBall_covering_tsum_measure_le volume
      (ε := (ε : ℝ≥0∞)) (by positivity)
      (fun _ => Ioo 0 (a / 2)) S hf
  let : Countable t := ht.to_subtype
  let ν : OuterMeasure (Euc d) :=
    OuterMeasure.mkMetric'.pre (fun U => ediam U ^ (d : ℝ)) ρ
  have hcov' : S ⊆ ⋃ x : t, closedBall (x : Euc d) (r x) := by
    rwa [iUnion_subtype]
  calc
    Slabs.factor d * ν S ≤ Slabs.factor d * ∑' x : t, ν (closedBall (x : Euc d) (r x)) :=
      mul_le_mul_right ((measure_mono hcov').trans (measure_iUnion_le _)) _
    _ ≤ ∑' x : t, volume (closedBall (x : Euc d) (r x)) := by
      rw [← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun x => ?_
      have hx := hr x x.property
      have hdia : ediam (closedBall (x : Euc d) (r x)) ≤ ρ := by
        refine ediam_closedBall_le.trans (le_trans ?_ haρ.le)
        rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
        exact ENNReal.ofReal_le_ofReal (by linarith [hx.2])
      exact (mul_le_mul_right (OuterMeasure.mkMetric'.pre_le hdia) _).trans
        (ball_cost_le hd x hx.1)
    _ ≤ volume S + ε := hsum

/-- Mathlib uses diameter powers. On the Euclidean base the factor is ω_d / 2^d. -/
theorem volume_eq_hausdorff (hd : 1 ≤ d) (S : Set (Euc d)) :
    volume S = Slabs.factor d * μH[(d : ℝ)] S :=
  (Slabs.volume_le_hausdorff hd S).antisymm (normalized_le_volume hd S)

end Stacks.Polytope.Facet
