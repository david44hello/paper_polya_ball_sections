-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core

@[expose] public noncomputable section

namespace Stacks.Edges

open Drum Set Metric MeasureTheory
open scoped RealInnerProductSpace

variable {d : ℕ}

private theorem normal_rank {u v a : Euc d} (huv : u ≠ v)
    (hu : ⟪u,a⟫ = 1) (hv : ⟪v,a⟫ = 1) :
    Module.finrank ℝ (Submodule.span ℝ ({u,v} : Set (Euc d))) = 2 := by
  have h : LinearIndependent ℝ ![u,v] := by
    rw [linearIndependent_fin2]
    change v ≠ 0 ∧ ∀ c : ℝ, c • v ≠ u
    constructor
    · intro hv0
      simp [hv0] at hv
    · intro c he
      rw [← he, real_inner_smul_left, hv, mul_one] at hu
      rw [hu, one_smul] at he
      exact huv he.symm
  have hr : range ![u,v] = ({u,v} : Set (Euc d)) := by
    ext x
    simp [or_comm]
  rw [← hr, finrank_span_eq_card h, Fintype.card_fin]

private theorem normal_orthogonal {u v a z : Euc d}
    (ha : ⟪u,a⟫ = 1 ∧ ⟪v,a⟫ = 1) (hz : ⟪u,z⟫ = 1 ∧ ⟪v,z⟫ = 1) :
    z - a ∈ (Submodule.span ℝ ({u,v} : Set (Euc d)))ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro w hw
  induction hw using Submodule.span_induction with
  | mem w hw =>
    rcases Set.mem_insert_iff.mp hw with rfl | hw
    · rw [inner_sub_right, hz.1, ha.1, sub_self]
    · rw [Set.mem_singleton_iff.mp hw, inner_sub_right, hz.2, ha.2, sub_self]
  | zero => exact inner_zero_left _
  | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
  | smul c x _ hx => rw [real_inner_smul_left, hx, mul_zero]

private theorem vol_unit (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    (volume (ball (0 : E) 1)).toReal = unitBallVol (Module.finrank ℝ E) := by
  let e := (stdOrthonormalBasis ℝ E).repr
  rw [unitBallVol, ← e.measurePreserving.measure_preimage measurableSet_ball.nullMeasurableSet]
  have he : e ⁻¹' ball (0 : Euc (Module.finrank ℝ E)) 1 = ball (0 : E) 1 := by
    ext x
    simp [Metric.mem_ball, dist_zero_right]
  rw [he]

private theorem projection_bound (K : Submodule ℝ (Euc d)) (x : Euc d) :
    ‖K.orthogonalProjectionOnto x‖ ≤ ‖x‖ :=
  (K.orthogonalProjectionOnto.le_opNorm x).trans
    (mul_le_of_le_one_left (norm_nonneg x) K.orthogonalProjectionOnto_norm_le)

/-- The projection of the tube onto the normal plane lies in a disk of radius `t`.
The complementary projection stays in a ball of radius `R`, even when its dimension is zero. -/
private theorem cylinder_bound (hd : 2 ≤ d) {R t : ℝ} (hr : 0 < R) (ht : 0 < t)
    (K : Submodule ℝ (Euc d)) (hk : Module.finrank ℝ K = 2)
    (a : Euc d) (S : Set (Euc d)) (hs : ∀ z ∈ S, z - a ∈ Kᗮ) :
    vol (ball (0 : Euc d) R ∩ thickening t S) ≤
      unitBallVol 2 * (R ^ (d - 2) * unitBallVol (d - 2)) * t ^ 2 := by
  have hk' : Module.finrank ℝ Kᗮ = d - 2 := by
    have h := K.finrank_add_finrank_orthogonal
    rw [hk, finrank_euclideanSpace_fin] at h
    exact Nat.add_left_cancel (h.trans (Nat.add_sub_of_le hd).symm)
  let f := WithLp.ofLp ∘ K.orthogonalDecomposition
  have hm : MeasurePreserving f :=
    (WithLp.volume_preserving_ofLp K Kᗮ).comp K.orthogonalDecomposition.measurePreserving
  let B := ball (K.orthogonalProjectionOnto a) t ×ˢ ball (0 : Kᗮ) R
  have hb : MeasurableSet B := measurableSet_ball.prod measurableSet_ball
  have hsub : ball (0 : Euc d) R ∩ thickening t S ⊆ f ⁻¹' B := by
    rintro x ⟨hx, hnear⟩
    obtain ⟨z, hz, hxz⟩ := mem_thickening_iff.mp hnear
    have he := Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr (hs z hz)
    rw [map_sub, sub_eq_zero] at he
    simp only [mem_preimage, f, Function.comp_apply, Submodule.orthogonalDecomposition_apply,
      WithLp.ofLp_toLp, B, mem_prod]
    constructor
    · rw [mem_ball, ← he, dist_eq_norm, ← map_sub]
      exact (projection_bound K _).trans_lt (by rwa [← dist_eq_norm])
    · rw [mem_ball, dist_zero_right] at hx ⊢
      exact (projection_bound Kᗮ x).trans_lt hx
  have hvol := hm.measure_preimage hb.nullMeasurableSet
  rw [Measure.volume_eq_prod, show B = _ ×ˢ _ from rfl, Measure.prod_prod] at hvol
  have hle := (measure_mono (μ := volume) hsub).trans_eq hvol
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top measure_ball_lt_top.ne
    measure_ball_lt_top.ne) hle).trans_eq ?_
  rw [ENNReal.toReal_mul, Measure.addHaar_ball_of_pos volume _ ht,
    Measure.addHaar_ball_of_pos volume _ hr, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
    vol_unit K, vol_unit Kᗮ, hk, hk']
  ring

private theorem unit_pos (n : ℕ) : 0 < unitBallVol n :=
  ENNReal.toReal_pos (Metric.measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne

/-- Uniform in the two normals, even for nearly parallel hyperplanes. -/
theorem pair_tube (d : ℕ) (hd : 2 ≤ d) (R : ℝ) (hr : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ u v : Euc d, u ≠ v → ∀ t : ℝ, 0 < t → t ≤ 1 →
      vol (Metric.ball (0 : Euc d) R ∩ Metric.thickening t {z | ⟪u,z⟫ = 1 ∧ ⟪v,z⟫ = 1}) ≤
        C * t^2 := by
  have hc := mul_pos (unit_pos 2) (mul_pos (pow_pos hr (d - 2)) (unit_pos (d - 2)))
  refine ⟨_, hc, fun u v huv t ht _ => ?_⟩
  rcases ({z : Euc d | ⟪u,z⟫ = 1 ∧ ⟪v,z⟫ = 1}).eq_empty_or_nonempty with h | ⟨a, ha⟩
  · rw [h, thickening_empty, inter_empty, vol, measure_empty, ENNReal.toReal_zero]
    exact (mul_pos hc (pow_pos ht 2)).le
  · exact cylinder_bound hd hr ht _ (normal_rank huv ha.1 ha.2) a _
      (fun _ hz => normal_orthogonal ha hz)

/-- The same bound for the union over all pairs of distinct normals in a finite family.
The constant depends only on the ambient dimension, the family size and the radius. -/
theorem finite_tube (d M : ℕ) (hd : 2 ≤ d) (R : ℝ) (hr : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ W : Fin M → Euc d, ∀ t : ℝ, 0 < t → t ≤ 1 →
      vol (Metric.ball (0 : Euc d) R ∩ Metric.thickening t
        {z | ∃ i j, W i ≠ W j ∧ ⟪W i,z⟫ = 1 ∧ ⟪W j,z⟫ = 1}) ≤ C * t^2 := by
  classical
  obtain ⟨C, hc, hp⟩ := pair_tube d hd R hr
  refine ⟨((M : ℝ)^2 + 1) * C, by positivity, fun W t ht ht' => ?_⟩
  let s := Finset.univ.filter (fun p : Fin M × Fin M => W p.1 ≠ W p.2)
  let U := fun p : Fin M × Fin M => ball (0 : Euc d) R ∩ thickening t
    {z | ⟪W p.1,z⟫ = 1 ∧ ⟪W p.2,z⟫ = 1}
  have hsub : ball (0 : Euc d) R ∩ thickening t
      {z | ∃ i j, W i ≠ W j ∧ ⟪W i,z⟫ = 1 ∧ ⟪W j,z⟫ = 1} ⊆ ⋃ p ∈ s, U p := by
    rintro x ⟨hx, hnear⟩
    obtain ⟨z, ⟨i, j, hij, hz⟩, hxz⟩ := mem_thickening_iff.mp hnear
    exact mem_iUnion₂.mpr ⟨(i,j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩,
      hx, mem_thickening_iff.mpr ⟨z, hz, hxz⟩⟩
  have hb : (⋃ p ∈ s, U p) ⊆ ball (0 : Euc d) R :=
    iUnion₂_subset fun _ _ => inter_subset_left
  have hcard : (s.card : ℝ) ≤ (M : ℝ)^2 := by
    have h : s.card ≤ M^2 := by simpa [sq] using Finset.card_le_univ s
    exact_mod_cast h
  calc
    _ ≤ volume.real (⋃ p ∈ s, U p) :=
      measureReal_mono hsub ((measure_mono hb).trans_lt measure_ball_lt_top).ne
    _ ≤ ∑ p ∈ s, volume.real (U p) := measureReal_biUnion_finset_le s U
    _ ≤ ∑ _p ∈ s, C * t^2 := Finset.sum_le_sum fun p h =>
      hp _ _ (Finset.mem_filter.mp h).2 t ht ht'
    _ = (s.card : ℝ) * (C * t^2) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((M : ℝ)^2 + 1) * (C * t^2) :=
      mul_le_mul_of_nonneg_right (hcard.trans (le_add_of_nonneg_right zero_le_one)) (by positivity)
    _ = _ := (mul_assoc _ _ _).symm

/-- An edge set needs only to be contained in the union of pairwise intersections. -/
theorem finite_tube_of_subset (d M : ℕ) (hd : 2 ≤ d) (R : ℝ) (hr : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ (W : Fin M → Euc d) (S : Set (Euc d)),
      S ⊆ {z | ∃ i j, W i ≠ W j ∧ ⟪W i,z⟫ = 1 ∧ ⟪W j,z⟫ = 1} →
      ∀ t : ℝ, 0 < t → t ≤ 1 →
        vol (Metric.ball (0 : Euc d) R ∩ Metric.thickening t S) ≤ C * t^2 := by
  obtain ⟨C, hc, h⟩ := finite_tube d M hd R hr
  refine ⟨C, hc, fun W S hs t ht ht' => ?_⟩
  refine le_trans ?_ (h W t ht ht')
  apply measureReal_mono _ ((measure_mono inter_subset_left).trans_lt measure_ball_lt_top).ne
  rintro x ⟨hx, hnear⟩
  obtain ⟨z, hz, hxz⟩ := mem_thickening_iff.mp hnear
  exact ⟨hx, mem_thickening_iff.mpr ⟨z, hs hz, hxz⟩⟩

end Stacks.Edges
