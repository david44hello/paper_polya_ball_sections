-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.StretchDefs

@[expose] public section

noncomputable section
namespace Stacks.Slabs

open Drum MeasureTheory Filter Set Topology Stacks.Stretch
open scoped ContDiff ENNReal RealInnerProductSpace

variable {d : ℕ}

/-! Orthogonal coordinates with the last coordinate in a prescribed direction. -/

abbrev Chart (d : ℕ) := WithLp 2 (Euc d × ℝ) ≃ₗᵢ[ℝ] Euc (d+1)

def coordinates (d : ℕ) : Chart d :=
  ((stdOrthonormalBasis ℝ (WithLp 2 (Euc d × ℝ))).reindex (finCongr (by
    rw [(WithLp.prodContinuousLinearEquiv 2 ℝ (Euc d) ℝ).toLinearEquiv.finrank_eq,
      Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self]))).repr

def join (F : Chart d) (z : Euc d × ℝ) := F (WithLp.toLp 2 z)
def base (F : Chart d) (x : Euc (d+1)) := (F.symm x).fst
def height (F : Chart d) (x : Euc (d+1)) := (F.symm x).snd

theorem join_continuous (F : Chart d) : Continuous (join F) :=
  F.continuous.comp (WithLp.prod_continuous_toLp _ _ _)

theorem join_preserving (F : Chart d) : MeasurePreserving (join F) :=
  F.measurePreserving.comp (WithLp.volume_preserving_toLp _ _)

@[simp] theorem base_join (F : Chart d) (x : Euc d) (t : ℝ) : base F (join F (x,t)) = x := by
  simp [base, join]

@[simp] theorem height_join (F : Chart d) (x : Euc d) (t : ℝ) : height F (join F (x,t)) = t := by
  simp [height, join]

@[simp] theorem join_base_height (F : Chart d) (x : Euc (d+1)) :
    join F (base F x, height F x) = x := F.apply_symm_apply x

theorem join_dist_sq (F : Chart d) (x y : Euc d) (s t : ℝ) :
    dist (join F (x,s)) (join F (y,t)) ^ 2 = dist x y ^ 2 + (s-t)^2 := by
  rw [join, join, F.isometry.dist_eq, WithLp.prod_dist_eq_of_L2, Real.sq_sqrt (by positivity)]
  change dist x y ^ 2 + dist s t ^ 2 = _
  rw [Real.dist_eq, sq_abs]

theorem join_norm_sq (F : Chart d) (x : Euc d) (s : ℝ) :
    ‖join F (x,s)‖ ^ 2 = ‖x‖ ^ 2 + s ^ 2 := by
  rw [join, F.norm_map, WithLp.prod_norm_sq_eq_of_L2]
  change ‖x‖ ^ 2 + ‖s‖ ^ 2 = _
  rw [Real.norm_eq_abs, sq_abs]

theorem dist_sq (F : Chart d) (x y : Euc (d+1)) :
    dist x y ^ 2 = dist (base F x) (base F y) ^ 2 + (height F x - height F y)^2 := by
  simpa only [join_base_height] using join_dist_sq F (base F x) (base F y) (height F x) (height F y)

theorem base_lipschitz (F : Chart d) : LipschitzWith 1 (base F) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul]
  nlinarith [dist_sq F x y, sq_nonneg (height F x - height F y), dist_nonneg (x := x) (y := y)]

theorem chart_of_unit {e : Euc (d+1)} (he : ‖e‖ = 1) :
    ∃ F : Chart d, ∀ x, height F x = ⟪e, x⟫ := by
  let v : WithLp 2 (Euc d × ℝ) := WithLp.toLp 2 (0,1)
  let w := coordinates d v
  have hw : ‖w‖ = ‖e‖ := by
    rw [he, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one]
    change ‖join (coordinates d) (0,1)‖ ^ 2 = _
    simp [join_norm_sq]
  let F := (coordinates d).trans (Submodule.span ℝ {w - e})ᗮ.reflection
  have hF : F v = e := Submodule.reflection_sub hw
  refine ⟨F, fun x => ?_⟩
  have h := F.inner_map_map v (F.symm x)
  rw [F.apply_symm_apply, hF, WithLp.prod_inner_apply] at h
  simpa [height, v, real_inner_comm] using h.symm

/-- One-dimensional fibers in orthogonal coordinates. -/
def fiber (F : Chart d) (S : Set (Euc (d+1))) (x : Euc d) :=
  {t : ℝ | join F (x,t) ∈ S}

theorem fiber_bounded (F : Chart d) {S : Set (Euc (d+1))} (hb : Bornology.IsBounded S)
    (x : Euc d) : Bornology.IsBounded (fiber F S x) := by
  obtain ⟨C,hC⟩ := Metric.isBounded_iff.mp hb
  refine Metric.isBounded_iff.mpr ⟨C, fun s hs t ht => ?_⟩
  have h := hC (show join F (x,s) ∈ S from hs) (show join F (x,t) ∈ S from ht)
  refine le_trans ?_ h
  rw [← sq_le_sq₀ dist_nonneg dist_nonneg, join_dist_sq, Real.dist_eq, sq_abs]
  simp

/-- Fubini followed by the layer cake identity for fiber lengths. -/
theorem volume_layers (F : Chart d) {S : Set (Euc (d+1))} (hs : MeasurableSet S)
    (hb : Bornology.IsBounded S) :
    volume S = ∫⁻ t in Ioi (0 : ℝ), volume {x | t < (volume (fiber F S x)).toReal} := by
  have hm : MeasurableSet (join F ⁻¹' S) := (join_preserving F).measurable hs
  have hf : Measurable (fun x => (volume (fiber F S x)).toReal) :=
    (measurable_measure_prodMk_left (ν := volume) hm).ennreal_toReal
  rw [← (join_preserving F).measure_preimage hs.nullMeasurableSet]
  change (volume.prod volume) (join F ⁻¹' S) = _
  rw [Measure.prod_apply hm, ← lintegral_eq_lintegral_meas_lt volume
    (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) hf.aemeasurable]
  exact lintegral_congr fun x =>
    (ENNReal.ofReal_toReal (fiber_bounded F hb x).measure_lt_top.ne).symm

end Stacks.Slabs
end
