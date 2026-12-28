-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.PolytopeGeometry
public import Stacks.SlabsCoordinates

@[expose] public noncomputable section

namespace Stacks.Polytope
open Drum MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

/-! Normal coordinates on nearest-wall cells. A wall contributes precisely on the
set of base points whose inward ray meets its cell at some positive depth.
The index order in `Body.cell` assigns duplicate walls only once. -/

namespace Facet

variable {d M : ℕ} (P : Body (d + 1) M) (i : Fin P.n)

def chart : Slabs.Chart d := (Slabs.chart_of_unit (P.unit i)).choose

/-- Depth is measured inwards from the supporting plane. -/
def point (s : ℝ) (y : Euc d) : Euc (d + 1) :=
  Slabs.join (chart P i) (y, P.offset i - s)

theorem point_continuous (s : ℝ) : Continuous (point P i s) :=
  (Slabs.join_continuous _).comp (continuous_id.prodMk continuous_const)

theorem ray_limit (y : Euc d) :
    Tendsto (fun s => point P i s y) (𝓝[>] 0) (𝓝 (point P i 0 y)) := by
  have h : Continuous (fun s => point P i s y) :=
    (Slabs.join_continuous _).comp (continuous_const.prodMk (continuous_const.sub continuous_id))
  exact h.continuousWithinAt

theorem gap_point (s : ℝ) (y : Euc d) : P.gap i (point P i s y) = s := by
  have hh : ∀ x, Slabs.height (chart P i) x = ⟪P.normal i, x⟫ :=
    (Slabs.chart_of_unit (P.unit i)).choose_spec
  rw [Body.gap, ← hh, point, Slabs.height_join, sub_sub_cancel]

theorem point_mem_region {s : ℝ} {y : Euc d} (hs : 0 < s)
    (hy : point P i s y ∈ P.cell i) : point P i s y ∈ P.region := by
  apply P.mem_region.mpr
  intro j
  exact hs.trans_le ((gap_point P i s y).symm.le.trans (hy.1 j))

theorem point_mem_piece (t s : ℝ) (y : Euc d) :
    point P i s y ∈ P.layer t ∩ P.cell i ↔
      s ∈ Ioc 0 t ∧ point P i s y ∈ P.cell i := by
  constructor
  · rintro ⟨⟨hx, j, hj⟩, hi⟩
    exact ⟨⟨(P.mem_region.mp hx i).trans_eq (gap_point P i s y),
      (gap_point P i s y).symm.trans_le ((hi.1 j).trans hj)⟩, hi⟩
  · rintro ⟨⟨hs, ht⟩, hi⟩
    exact ⟨⟨point_mem_region P i hs hi, i, (gap_point P i s y).trans_le ht⟩, hi⟩

/-- Every competing gap decreases by at most the distance travelled.
Thus all strict as well as weak comparisons persist on the way out. -/
theorem cell_mono {s t : ℝ} {y : Euc d} (hst : s ≤ t)
    (hy : point P i t y ∈ P.cell i) : point P i s y ∈ P.cell i := by
  have hd : dist (point P i s y) (point P i t y) = t - s := by
    rw [← sq_eq_sq₀ dist_nonneg (sub_nonneg.mpr hst), point, point, Slabs.join_dist_sq,
      dist_self]
    ring
  have h (j : Fin P.n) : P.gap j (point P i t y) - (t - s) ≤ P.gap j (point P i s y) := by
    have hle := (le_abs_self _).trans
      (abs_real_inner_le_norm (P.normal j) (point P i s y - point P i t y))
    rw [P.unit, one_mul, ← dist_eq_norm, hd, inner_sub_right] at hle
    unfold Body.gap
    linarith
  rw [Body.cell, Set.mem_ofPred_eq, gap_point]
  constructor
  · intro j
    have ht := hy.1 j
    rw [gap_point] at ht
    linarith [h j]
  · intro j hji
    have ht := hy.2 j hji
    rw [gap_point] at ht
    linarith [h j]

def footprint : Set (Euc d) := {y | ∃ t : ℝ, 0 < t ∧ point P i t y ∈ P.cell i}

theorem footprint_measurable : MeasurableSet (footprint P i) := by
  have he : footprint P i = ⋃ n : ℕ, point P i (1 / (n + 1 : ℝ)) ⁻¹' P.cell i := by
    ext y
    rw [mem_iUnion]
    constructor
    · rintro ⟨t, ht, hy⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt ht
      exact ⟨n, cell_mono P i hn.le hy⟩
    · rintro ⟨n, hn⟩
      exact ⟨1 / (n + 1 : ℝ), by positivity, hn⟩
  rw [he]
  exact MeasurableSet.iUnion fun _ => (point_continuous P i _).measurable (P.cell_measurable i)

theorem footprint_bounded : Bornology.IsBounded (footprint P i) := by
  refine ((Slabs.base_lipschitz (chart P i)).isBounded_image P.bounded).subset ?_
  rintro y ⟨t, ht, hy⟩
  exact ⟨point P i t y, point_mem_region P i ht hy, Slabs.base_join _ _ _⟩

theorem eventually_cell {y : Euc d} (hy : y ∈ footprint P i) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), point P i s y ∈ P.cell i := by
  obtain ⟨t, ht, h⟩ := hy
  filter_upwards [Ioc_mem_nhdsGT ht] with s hs
  exact cell_mono P i hs.2 h

theorem endpoint_mem_frontier {y : Euc d} (hy : y ∈ footprint P i) :
    point P i 0 y ∈ frontier P.region := by
  rw [frontier, P.isOpen.interior_eq]
  constructor
  · apply mem_closure_of_tendsto (ray_limit P i y)
    filter_upwards [self_mem_nhdsWithin, eventually_cell P i hy] with s hs h
    exact point_mem_region P i hs h
  · intro hx
    exact (P.mem_region.mp hx i).ne (gap_point P i 0 y).symm

/-- Lebesgue measure on the contributing base, placed at the endpoints. -/
def area : Measure (Euc (d + 1)) :=
  (volume.restrict (footprint P i)).map (point P i 0)

instance area_finite : IsFiniteMeasure (area P i) := by
  let : IsFiniteMeasure (volume.restrict (footprint P i)) :=
    isFiniteMeasure_restrict.mpr (footprint_bounded P i).measure_lt_top.ne
  exact Measure.isFiniteMeasure_map _ _

theorem area_frontier : ∀ᵐ z ∂area P i, z ∈ frontier P.region := by
  apply (ae_map_iff (point_continuous P i 0).measurable.aemeasurable
    isClosed_frontier.measurableSet).mpr
  filter_upwards [ae_restrict_mem (footprint_measurable P i)] with y hy
  exact endpoint_mem_frontier P i hy

variable {f : Euc (d + 1) → ℝ}

theorem area_integrable (hf : Continuous f) : Integrable f (area P i) := by
  have h : IntegrableOn f (closure P.region) (area P i) :=
    hf.continuousOn.integrableOn_compact P.bounded.isCompact_closure
  have ha : ∀ᵐ z ∂area P i, z ∈ closure P.region :=
    (area_frontier P i).mono fun _ hz => frontier_subset_closure hz
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem ha] at h

/-- At positive depth the cell condition already implies the region condition. -/
def slice (f : Euc (d + 1) → ℝ) (s : ℝ) : ℝ :=
  ∫ y, (P.cell i).indicator f (point P i s y)

theorem slice_limit (hf : Continuous f) :
    Tendsto (slice P i f) (𝓝[>] 0) (𝓝 (∫ z, f z ∂area P i)) := by
  obtain ⟨C, hC⟩ := P.bounded.isCompact_closure.exists_bound_of_continuousOn hf.continuousOn
  have hm := footprint_measurable P i
  have hz (s : ℝ) (hs : 0 < s) (y : Euc d) (hy : y ∉ footprint P i) :
      (P.cell i).indicator f (point P i s y) = 0 :=
    indicator_of_notMem (fun h => hy ⟨s, hs, h⟩) _
  rw [area, integral_map (point_continuous P i 0).measurable.aemeasurable
    hf.aestronglyMeasurable, ← integral_indicator hm]
  refine tendsto_integral_filter_of_dominated_convergence
    (F := fun s y => (P.cell i).indicator f (point P i s y))
    ((footprint P i).indicator fun _ => C) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun s =>
      ((hf.measurable.indicator (P.cell_measurable i)).comp
        (point_continuous P i s).measurable).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with s hs
    refine ae_of_all _ fun y => ?_
    by_cases hy : y ∈ footprint P i
    · rw [indicator_of_mem hy]
      by_cases hc : point P i s y ∈ P.cell i
      · rw [indicator_of_mem hc]
        exact hC _ (subset_closure (point_mem_region P i hs hc))
      · rw [indicator_of_notMem hc, norm_zero]
        exact (norm_nonneg _).trans (hC _ (frontier_subset_closure (endpoint_mem_frontier P i hy)))
    · rw [hz s hs y hy, norm_zero, indicator_of_notMem hy]
  · exact (integrable_indicator_iff hm).mpr
      (integrableOn_const (footprint_bounded P i).measure_lt_top.ne)
  · refine ae_of_all _ fun y => ?_
    by_cases hy : y ∈ footprint P i
    · rw [indicator_of_mem hy]
      refine (hf.continuousAt.tendsto.comp (ray_limit P i y)).congr' ?_
      filter_upwards [eventually_cell P i hy] with s hs
      exact (indicator_of_mem hs f).symm
    · rw [indicator_of_notMem hy]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (hz s hs y hy).symm

theorem preserving :
    MeasurePreserving (fun z : Euc d × ℝ => point P i z.2 z.1)
      (volume.prod volume) volume := by
  have hj : MeasurePreserving (Slabs.join (chart P i)) (volume.prod volume) volume := by
    rw [← Measure.volume_eq_prod]
    exact Slabs.join_preserving _
  exact hj.comp ((MeasurePreserving.id volume).prod
    (Measure.measurePreserving_sub_left volume (P.offset i)))

theorem piece_integrable (hf : Continuous f) (t : ℝ) :
    IntegrableOn f (P.layer t ∩ P.cell i) := by
  have h : IntegrableOn f (closure P.region) :=
    hf.continuousOn.integrableOn_compact P.bounded.isCompact_closure
  exact h.mono_set (inter_subset_left.trans ((P.layer_subset t).trans subset_closure))

/-- Fubini in orthogonal coordinates, with depth as the outer variable. -/
theorem piece_integral (hf : Continuous f) (t : ℝ) :
    IntegrableOn (slice P i f) (Ioc 0 t) ∧
      (∫ z in P.layer t ∩ P.cell i, f z) = ∫ s in Ioc 0 t, slice P i f s := by
  let g := (P.layer t ∩ P.cell i).indicator f
  let Φ := fun z : Euc d × ℝ => point P i z.2 z.1
  have hm := (P.layer_measurable t).inter (P.cell_measurable i)
  have hg : Integrable g := (piece_integrable P i hf t).integrable_indicator hm
  have hp : MeasurePreserving Φ (volume.prod volume) volume := preserving P i
  have hi := hp.integrable_comp_of_integrable hg
  have he : (fun s => ∫ y, (g ∘ Φ) (y,s)) = (Ioc 0 t).indicator (slice P i f) := by
    funext s
    by_cases hs : s ∈ Ioc 0 t
    · rw [indicator_of_mem hs]
      unfold slice
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      change (P.layer t ∩ P.cell i).indicator f (point P i s y) =
        (P.cell i).indicator f (point P i s y)
      by_cases hc : point P i s y ∈ P.cell i
      · rw [indicator_of_mem ((point_mem_piece P i t s y).mpr ⟨hs, hc⟩), indicator_of_mem hc]
      · rw [indicator_of_notMem (fun h => hc ((point_mem_piece P i t s y).mp h).2),
          indicator_of_notMem hc]
    · rw [indicator_of_notMem hs]
      apply integral_eq_zero_of_ae
      exact ae_of_all _ fun y =>
        indicator_of_notMem (fun h => hs ((point_mem_piece P i t s y).mp h).1) f
  constructor
  · rw [← integrable_indicator_iff measurableSet_Ioc, ← he]
    exact hi.integral_prod_right
  · rw [← integral_indicator hm, ← integral_indicator measurableSet_Ioc, ← he,
      ← integral_prod_symm (g ∘ Φ) hi]
    have hmap : AEStronglyMeasurable g ((volume.prod volume).map Φ) := by
      rw [hp.map_eq]
      exact hg.aestronglyMeasurable
    exact (congrArg (fun μ => ∫ z, g z ∂μ) hp.map_eq.symm).trans
      (integral_map hp.measurable.aemeasurable hmap)

/-- A right-hand limit is also the limit of the averages on shrinking intervals. -/
private theorem average_limit {g : ℝ → ℝ} {c : ℝ}
    (hi : ∀ t, IntegrableOn g (Ioc 0 t)) (h : Tendsto g (𝓝[>] 0) (𝓝 c)) :
    Tendsto (fun t => (∫ s in Ioc 0 t, g s) / t) (𝓝[>] 0) (𝓝 c) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (Metric.tendsto_nhds.mp h (ε / 2) (half_pos hε))
  filter_upwards [Ioc_mem_nhdsGT hδ] with t ht
  have ht0 : 0 < t := ht.1
  have hb : ∀ s ∈ Ioc 0 t, ‖g s - c‖ ≤ ε / 2 := by
    intro s hs
    rw [← dist_eq_norm]
    exact (show dist (g s) c < ε / 2 from hsub ⟨hs.1, hs.2.trans ht.2⟩).le
  have hle := norm_setIntegral_le_of_norm_le_const (μ := volume) measure_Ioc_lt_top hb
  rw [integral_sub (hi t) (integrableOn_const measure_Ioc_lt_top.ne),
    setIntegral_const, smul_eq_mul, Real.volume_real_Ioc, sub_zero, max_eq_left ht0.le] at hle
  rw [dist_eq_norm, div_sub' ht0.ne', norm_div, Real.norm_of_nonneg ht0.le]
  exact ((div_le_iff₀ ht0).mpr hle).trans_lt (half_lt_self hε)

theorem piece_limit (hf : Continuous f) :
    Tendsto (fun t : ℝ => (∫ z in P.layer t ∩ P.cell i, f z) / t)
      (𝓝[>] 0) (𝓝 (∫ z, f z ∂area P i)) := by
  refine (average_limit (fun t => (piece_integral P i hf t).1)
    (slice_limit P i hf)).congr' (Eventually.of_forall fun t => ?_)
  exact congrArg (· / t) (piece_integral P i hf t).2.symm

/-- The sum of the endpoint measures of the nearest-wall cells. -/
def boundary (P : Body (d + 1) M) : Measure (Euc (d + 1)) :=
  ∑ i, area P i

instance boundary_finite : IsFiniteMeasure (boundary P) := by
  unfold boundary
  infer_instance

theorem boundary_frontier : ∀ᵐ z ∂boundary P, z ∈ frontier P.region := by
  rw [boundary, ← Measure.sum_fintype, Measure.ae_sum_iff]
  exact area_frontier P

theorem layer_integral (hf : Continuous f) (t : ℝ) :
    (∫ z in P.layer t, f z) = ∑ i, ∫ z in P.layer t ∩ P.cell i, f z := by
  have hu : P.layer t = ⋃ i, P.layer t ∩ P.cell i := by
    ext x
    simp [P.exists_cell x]
  conv_lhs => rw [hu]
  refine integral_iUnion_fintype
    (fun i => (P.layer_measurable t).inter (P.cell_measurable i)) ?_
    (fun i => piece_integrable P i hf t)
  intro i j hij
  exact Disjoint.mono inter_subset_right inter_subset_right (P.cell_disjoint hij)

theorem layer_limit (hf : Continuous f) :
    Tendsto (fun t : ℝ => (∫ z in P.layer t, f z) / t)
      (𝓝[>] 0) (𝓝 (∫ z, f z ∂boundary P)) := by
  rw [boundary, integral_finsetSum_measure (fun i _ => area_integrable P i hf)]
  refine (tendsto_finsetSum _ (fun i _ => piece_limit P i hf)).congr'
    (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [layer_integral P hf t, Finset.sum_div]

theorem boundary_mass : (boundary P).real univ = P.surface := by
  apply tendsto_nhds_unique _ P.surface_limit
  simpa only [setIntegral_const, smul_eq_mul, mul_one, integral_const, Measure.real, vol,
    Measure.restrict_apply_univ]
    using layer_limit P (f := fun _ => 1) continuous_const

end Facet

/-- The boundary measure recovers every continuous weight from the inner layers. -/
theorem facet_area {d M : ℕ} (hd : 2 ≤ d) (P : Body d M) :
    ∃ μ : Measure (Euc d), IsFiniteMeasure μ ∧ μ.real univ = P.surface ∧
      (∀ᵐ z ∂μ, z ∈ frontier P.region) ∧
      ∀ f : Euc d → ℝ, Continuous f →
        Tendsto (fun t : ℝ => (∫ z in P.layer t, f z) / t) (𝓝[>] 0) (𝓝 (∫ z, f z ∂μ)) := by
  cases d with
  | zero => omega
  | succ d =>
    exact ⟨Facet.boundary P, inferInstance, Facet.boundary_mass P, Facet.boundary_frontier P,
      fun _ hf => Facet.layer_limit P hf⟩

end Stacks.Polytope
