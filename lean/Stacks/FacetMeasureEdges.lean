-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Stacks.FacetArea
public import Drum.Analysis

@[expose] public noncomputable section

namespace Stacks.Polytope.Facet
open Drum MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal

variable {d M : ℕ}

/-! The point map embeds each base isometrically in its supporting plane.
The cell order separates duplicate walls even at depth zero. -/

variable (P : Body (d + 1) M) (i j : Fin P.n)

theorem point_isometry (s : ℝ) : Isometry (point P i s) := by
  apply Isometry.of_dist_eq
  intro y z
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, point, point, Slabs.join_dist_sq]
  simp

/-- The part of wall i reached by the inward rays defining its footprint. -/
def endpoints : Set (Euc (d + 1)) := point P i 0 '' footprint P i

theorem endpoints_measurable : MeasurableSet (endpoints P i) :=
  (point_isometry P i 0).isClosedEmbedding.measurableEmbedding.measurableSet_image'
    (footprint_measurable P i)

theorem endpoints_subset : endpoints P i ⊆ frontier P.region ∩ P.cell i := by
  rintro _ ⟨y, hy, rfl⟩
  refine ⟨endpoint_mem_frontier P i hy, ?_⟩
  obtain ⟨s, hs, h⟩ := hy
  exact cell_mono P i hs.le h

theorem endpoints_disjoint :
    Pairwise (Function.onFun Disjoint (endpoints P)) := by
  intro i j hij
  exact Disjoint.mono ((endpoints_subset P i).trans inter_subset_right)
    ((endpoints_subset P j).trans inter_subset_right) (P.cell_disjoint hij)

private theorem height_eq (x : Euc (d + 1)) :
    Slabs.height (chart P i) x = ⟪P.normal i, x⟫ :=
  (Slabs.chart_of_unit (P.unit i)).choose_spec x

theorem point_base_of_gap_zero {x : Euc (d + 1)} (hx : P.gap i x = 0) :
    point P i 0 (Slabs.base (chart P i) x) = x := by
  rw [point, sub_zero, sub_eq_zero.mp hx, ← height_eq P i x, Slabs.join_base_height]

/-- The competing gap written in the chart of i. -/
private theorem gap_in_chart (s : ℝ) (y : Euc d) :
    P.gap j (point P i s y) =
      P.offset j - (⟪Slabs.base (chart P i) (P.normal j), y⟫ +
        (P.offset i - s) * ⟪P.normal i, P.normal j⟫) := by
  let F := chart P i
  have h := F.inner_map_map (F.symm (P.normal j)) (WithLp.toLp 2 (y, P.offset i - s))
  rw [F.apply_symm_apply, WithLp.prod_inner_apply] at h
  rw [Body.gap, ← height_eq P i (P.normal j)]
  exact congrArg (P.offset j - ·) h

private theorem level_null {v : Euc d} (hv : v ≠ 0) (b : ℝ) :
    μH[(d : ℝ)] {y : Euc d | ⟪v, y⟫ = b} = 0 := by
  let A : AffineSubspace ℝ (Euc d) :=
    { carrier := {y | ⟪v, y⟫ = b}
      smul_vsub_vadd_mem' := by
        intro c x y z hx hy hz
        simp only [mem_ofPred_eq, vsub_eq_sub, vadd_eq_add, inner_add_right,
          real_inner_smul_right, inner_sub_right] at *
        rw [hx, hy, hz, sub_self, mul_zero, zero_add] }
  apply Measure.addHaar_affineSubspace μH[(d : ℝ)] A
  intro h
  have he (x : Euc d) : ⟪v, x⟫ = b := by
    change x ∈ A
    rw [h]
    exact AffineSubspace.mem_top ℝ _ _
  exact hv (inner_self_eq_zero.mp ((he v).trans ((he 0).symm.trans (inner_zero_right _))))

/-- Two active walls with distinct unit normals cannot have parallel normals.
Opposite orientations are excluded by any interior point of the body. -/
private theorem base_ne_zero {x : Euc (d + 1)}
    (hi : P.gap i x = 0) (hj : P.gap j x = 0) (hne : P.normal i ≠ P.normal j) :
    Slabs.base (chart P i) (P.normal j) ≠ 0 := by
  intro hz
  have h := Slabs.join_norm_sq (chart P i) (Slabs.base (chart P i) (P.normal j))
    (Slabs.height (chart P i) (P.normal j))
  rw [Slabs.join_base_height, hz, norm_zero, P.unit, height_eq] at h
  have hor : ⟪P.normal i, P.normal j⟫ = 1 ∨ ⟪P.normal i, P.normal j⟫ = -1 := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    linarith
  rcases hor with ha | ha
  · exact hne ((inner_eq_one_iff_of_norm_eq_one (P.unit i) (P.unit j)).mp ha)
  · have hneg := (inner_eq_neg_one_iff_of_norm_eq_one (P.unit i) (P.unit j)).mp ha
    obtain ⟨z, hz⟩ := P.inside
    have hzi := hz i
    unfold Body.gap at hi hj
    rw [hneg, inner_neg_left] at hi hzi
    linarith [hz j]

/-- The intersection of two supporting planes with different normals is null. -/
theorem tie_null (hne : P.normal i ≠ P.normal j) :
    μH[(d : ℝ)] {x | P.gap i x = 0 ∧ P.gap j x = 0} = 0 := by
  rcases eq_empty_or_nonempty {x | P.gap i x = 0 ∧ P.gap j x = 0} with h | ⟨x, hi, hj⟩
  · rw [h, measure_empty]
  let v := Slabs.base (chart P i) (P.normal j)
  let b := P.offset j - P.offset i * ⟪P.normal i, P.normal j⟫
  have hm : μH[(d : ℝ)] (point P i 0 '' {y | ⟪v, y⟫ = b}) = 0 := by
    rw [(point_isometry P i 0).hausdorffMeasure_image (.inl (by positivity))]
    exact level_null (base_ne_zero P i j hi hj hne) b
  refine measure_mono_null ?_ hm
  rintro z ⟨hzi, hzj⟩
  refine ⟨Slabs.base (chart P i) z, ?_, point_base_of_gap_zero P i hzi⟩
  rw [← point_base_of_gap_zero P i hzi, gap_in_chart, sub_zero] at hzj
  simp only [mem_ofPred_eq, v, b]
  linarith

theorem gap_zero_of_frontier_cell {x : Euc (d + 1)}
    (hx : x ∈ frontier P.region ∩ P.cell i) : P.gap i x = 0 := by
  rw [frontier, P.isOpen.interior_eq] at hx
  refine le_antisymm (le_of_not_gt fun hp => hx.1.2
    (P.mem_region.mpr fun j => hp.trans_le (hx.2.1 j))) ?_
  have h : P.region ⊆ {z | 0 ≤ P.gap i z} := fun _ hz => (P.mem_region.mp hz i).le
  exact closure_minimal h (isClosed_le continuous_const (P.gap_continuous i)) hx.1.1

private theorem gap_step (s : ℝ) (y : Euc d) :
    P.gap j (point P i s y) = P.gap j (point P i 0 y) +
      s * ⟪P.normal i, P.normal j⟫ := by
  rw [gap_in_chart, gap_in_chart]
  ring

/-- A positive depth in the cell forces every wall active at the endpoint
to have the same normal. -/
theorem normal_eq_of_endpoint {x : Euc (d + 1)} (hx : x ∈ endpoints P i)
    (hj : P.gap j x = 0) : P.normal i = P.normal j := by
  obtain ⟨y, ⟨s, hs, hc⟩, rfl⟩ := hx
  have h := hc.1 j
  rw [gap_point, gap_step, hj, zero_add] at h
  apply (inner_eq_one_iff_of_norm_eq_one (𝕜 := ℝ) (P.unit i) (P.unit j)).mp
  refine le_antisymm (real_inner_le_one_of_norm_eq_one (P.unit i) (P.unit j)) ?_
  exact (mul_le_mul_iff_right₀ hs).mp (by rwa [mul_one])

/-- Inactive walls have strictly positive slack for all sufficiently short
steps. Active duplicate walls remain tied, with the same index winning. -/
private theorem footprint_of_no_tie {y : Euc d} (hc : point P i 0 y ∈ P.cell i)
    (hn : ∀ j, P.gap j (point P i 0 y) = 0 → P.normal i = P.normal j) :
    y ∈ footprint P i := by
  have he : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ j, s ≤ P.gap j (point P i s y) ∧
      (j < i → s < P.gap j (point P i s y)) := by
    rw [eventually_all]
    intro j
    have hj := hc.1 j
    rw [gap_point] at hj
    rcases hj.eq_or_lt with h | h
    · have hji : ¬j < i := by
        intro hji
        have hlt := hc.2 j hji
        rw [gap_point, ← h] at hlt
        exact lt_irrefl _ hlt
      refine Eventually.of_forall fun s => ⟨?_, fun h => (hji h).elim⟩
      rw [gap_step, ← h, ← hn j h.symm, real_inner_self_eq_norm_sq, P.unit]
      simp
    · have hl : Tendsto (fun s => P.gap j (point P i s y)) (𝓝[>] 0)
          (𝓝 (P.gap j (point P i 0 y))) :=
        (P.gap_continuous j).continuousAt.tendsto.comp (ray_limit P i y)
      have hs : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      filter_upwards [hs.eventually_lt hl h] with s hs'
      exact ⟨hs'.le, fun _ => hs'⟩
  have hpos : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s := self_mem_nhdsWithin
  obtain ⟨s, hs, h⟩ := (hpos.and he).exists
  refine ⟨s, hs, ?_⟩
  rw [Body.cell, mem_ofPred_eq, gap_point]
  exact ⟨fun j => (h j).1, fun j => (h j).2⟩

/-- Exact endpoint characterization, before discarding any null sets. -/
theorem mem_endpoints_iff {x : Euc (d + 1)} :
    x ∈ endpoints P i ↔ x ∈ frontier P.region ∩ P.cell i ∧
      ∀ j, P.gap j x = 0 → P.normal i = P.normal j := by
  constructor
  · exact fun hx => ⟨endpoints_subset P i hx, fun j => normal_eq_of_endpoint P i j hx⟩
  rintro ⟨hx, hn⟩
  have he := point_base_of_gap_zero P i (gap_zero_of_frontier_cell P i hx)
  refine ⟨Slabs.base (chart P i) x, footprint_of_no_tie P i ?_ ?_, he⟩
  · rw [he]
    exact hx.2
  · rwa [he]

/-- The cell split of the frontier and the footprint split agree modulo null sets. -/
theorem frontier_cell_ae_endpoints :
    frontier P.region ∩ P.cell i =ᵐ[μH[(d : ℝ)]] endpoints P i := by
  rw [ae_eq_set, sdiff_eq_empty.mpr (endpoints_subset P i), measure_empty]
  refine ⟨?_, rfl⟩
  have hnull : μH[(d : ℝ)] (⋃ j, ⋃ (_ : P.normal i ≠ P.normal j),
      {x | P.gap i x = 0 ∧ P.gap j x = 0}) = 0 :=
    measure_iUnion_null fun j => measure_iUnion_null fun h => tie_null P i j h
  refine measure_mono_null ?_ hnull
  rintro x ⟨hx, h⟩
  rw [mem_endpoints_iff, and_iff_right hx] at h
  push Not at h
  obtain ⟨j, hj, hne⟩ := h
  exact mem_iUnion₂.mpr ⟨j, hne, gap_zero_of_frontier_cell P i hx, hj⟩

theorem frontier_ae_endpoints :
    frontier P.region =ᵐ[μH[(d : ℝ)]] ⋃ i, endpoints P i := by
  have hu : frontier P.region = ⋃ i, frontier P.region ∩ P.cell i := by
    ext x
    simp [P.exists_cell x]
  rw [hu]
  exact EventuallyEqSet.iUnion (frontier_cell_ae_endpoints P)

theorem frontier_sdiff_endpoints_null :
    μH[(d : ℝ)] (frontier P.region \ ⋃ i, endpoints P i) = 0 :=
  (ae_eq_set.mp (frontier_ae_endpoints P)).1

/-- Almost every frontier point has a unique wall index and base coordinate. -/
theorem ae_existsUnique_endpoint :
    ∀ᵐ x ∂(μH[(d : ℝ)]).restrict (frontier P.region),
      ∃! p : Fin P.n × Euc d, p.2 ∈ footprint P p.1 ∧ point P p.1 0 p.2 = x := by
  rw [Measure.restrict_congr_set (frontier_ae_endpoints P)]
  filter_upwards [ae_restrict_mem (MeasurableSet.iUnion (endpoints_measurable P))] with x hx
  obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.mp hx
  refine ⟨(i, y), ⟨hy, rfl⟩, ?_⟩
  rintro ⟨j, z⟩ ⟨hz, he⟩
  have hji : j = i := by
    by_contra hne
    exact disjoint_left.mp (endpoints_disjoint P hne) ⟨z, hz, he⟩ ⟨y, hy, rfl⟩
  subst j
  exact Prod.ext rfl ((point_isometry P i 0).injective he)

end Stacks.Polytope.Facet
