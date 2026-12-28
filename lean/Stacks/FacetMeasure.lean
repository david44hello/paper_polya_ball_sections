-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Stacks.FacetArea
public import Drum.Analysis
public import Stacks.FacetMeasureEdges
public import Stacks.FacetMeasureFlat

@[expose] public noncomputable section

namespace Stacks.Polytope.Facet
open Drum MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal

variable {d M : ℕ}

/-! Surface measure of a polytope. The chart images are disjoint and
exhaust the frontier up to a Hausdorff null set. Normalizing the resulting
measure gives the boundary measure of FacetArea and its layer limits. -/

theorem hausdorff_frontier (P : Body (d + 1) M) :
    μH[(d : ℝ)] (frontier P.region) = ∑ i, μH[(d : ℝ)] (footprint P i) := by
  rw [measure_congr (frontier_ae_endpoints P),
    measure_iUnion (endpoints_disjoint P) (endpoints_measurable P), tsum_fintype]
  exact Finset.sum_congr rfl fun i _ =>
    (point_isometry P i 0).hausdorffMeasure_image (.inl (by positivity)) _

theorem hausdorff_frontier_lt_top (P : Body (d + 1) M) :
    μH[(d : ℝ)] (frontier P.region) < ∞ := by
  rw [hausdorff_frontier, ENNReal.sum_lt_top]
  exact fun i _ => (footprint_bounded P i).measure_lt_top

/-- Each endpoint measure is normalized Hausdorff measure on that wall's
contributing image, with the same choice of representative for duplicate walls. -/
theorem area_eq (hd : 1 ≤ d) (P : Body (d + 1) M) (i : Fin P.n) :
    area P i = Slabs.factor d • (μH[(d : ℝ)]).restrict (endpoints P i) := by
  ext S hS
  rw [area, Measure.map_apply (point_continuous P i 0).measurable hS,
    Measure.restrict_apply ((point_continuous P i 0).measurable hS), volume_eq_hausdorff hd,
    smul_apply, smul_eq_mul, Measure.restrict_apply hS, endpoints,
    ← image_preimage_inter, (point_isometry P i 0).hausdorffMeasure_image (.inl (by positivity))]

/-- Equality of measures on ambient space, including all Borel restrictions. -/
theorem boundary_eq (hd : 1 ≤ d) (P : Body (d + 1) M) :
    boundary P = ENNReal.ofReal (unitBallVol d / 2^d) •
      (μH[(d : ℝ)]).restrict (frontier P.region) := by
  rw [boundary, Measure.restrict_congr_set (frontier_ae_endpoints P),
    Measure.restrict_iUnion (endpoints_disjoint P) (endpoints_measurable P),
    Measure.sum_fintype, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => area_eq hd P i

private theorem factor_toReal (d : ℕ) :
    (ENNReal.ofReal (unitBallVol d / 2^d)).toReal = unitBallVol d / 2^d :=
  ENNReal.toReal_ofReal (ENNReal.ofReal_pos.mp (Slabs.factor_pos d)).le

/-- Part A, Theorem A1.5 with Mathlib's diameter convention for Hausdorff measure. -/
theorem surface_eq (hd : 1 ≤ d) (P : Body (d + 1) M) :
    P.surface = unitBallVol d / 2^d * (μH[(d : ℝ)]).real (frontier P.region) := by
  rw [← boundary_mass P, boundary_eq hd P, measureReal_ennreal_smul_apply, factor_toReal,
    Measure.real, Measure.restrict_apply_univ]
  rfl

/-- The same normalization applies to the continuous weighted inner-layer limit. -/
theorem layer_limit_hausdorff (hd : 1 ≤ d) (P : Body (d + 1) M)
    {f : Euc (d + 1) → ℝ} (hf : Continuous f) :
    Tendsto (fun t : ℝ => (∫ z in P.layer t, f z) / t) (𝓝[>] 0)
      (𝓝 (unitBallVol d / 2^d * ∫ z in frontier P.region, f z ∂μH[(d : ℝ)])) := by
  have h := layer_limit P hf
  rwa [boundary_eq hd P, integral_smul_measure, factor_toReal, smul_eq_mul] at h

end Stacks.Polytope.Facet
