-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.SectionBVGap

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology Drum Real
open scoped ENNReal ContDiff RealInnerProductSpace

namespace Stacks.SectionBV

variable {d : ℕ} {e : Euc d} {U : Set (Euc d)}

abbrev Plane (e : Euc d) := ↥((ℝ ∙ e)ᗮ)

def coords (e : Euc d) (p : ℝ × Plane e) : Euc d := (p.2 : Euc d) + p.1 • e

def slice (e : Euc d) (U : Set (Euc d)) (t : ℝ) : Set (Plane e) :=
  {x | (x : Euc d) + t • e ∈ U}

theorem slice_open (ho : IsOpen U) (e : Euc d) (t : ℝ) : IsOpen (slice e U t) :=
  ho.preimage (show Continuous (fun x : Plane e => (x : Euc d) + t • e) by fun_prop)

/-- Height times orthogonal Lebesgue measure gives ambient Lebesgue measure.
Both factors use the canonical inner product space volumes. -/
theorem coords_preserving (he : ‖e‖ = 1) :
    MeasurePreserving (coords e) (volume.prod volume) volume := by
  let L := ℝ ∙ e
  let i : ℝ ≃ₗᵢ[ℝ] L := LinearIsometryEquiv.toSpanUnitSingleton e he
  have hp := i.measurePreserving.prod (MeasurePreserving.id (volume : Measure (Plane e)))
  have hq := (WithLp.volume_preserving_toLp L (Plane e)).comp hp
  have hr := L.orthogonalDecomposition.symm.measurePreserving.comp hq
  have heq : coords e =
      ⇑L.orthogonalDecomposition.symm ∘ WithLp.toLp 2 ∘ Prod.map (⇑i) id := by
    funext p
    simp only [Function.comp_apply, Submodule.orthogonalDecomposition_symm_apply]
    exact add_comm _ _
  rw [heq]
  exact hr

theorem slice_measurable (he : ‖e‖ = 1) (hu : MeasurableSet U) :
    Measurable (fun t => volume (slice e U t)) :=
  measurable_measure_prodMk_left ((coords_preserving he).measurable hu)

theorem volume_slices (he : ‖e‖ = 1) (hu : MeasurableSet U) :
    volume U = ∫⁻ t, volume (slice e U t) := by
  have h := coords_preserving he
  rw [← h.measure_preimage hu.nullMeasurableSet, Measure.prod_apply (h.measurable hu)]
  rfl

theorem gap_slice (e : Euc d) (U : Set (Euc d)) (v : Plane e) (t : ℝ) :
    slice e (gap U (v : Euc d)) t = gap (slice e U t) v := by
  ext x
  simp only [slice, gap, mem_ofPred_eq, mem_union, Set.mem_sdiff, Submodule.coe_sub,
    show (x : Euc d) + t • e - (v : Euc d) = (x : Euc d) - v + t • e by abel]

/-- Joint measurability of the section difference volume, with translation and
height varying simultaneously. -/
theorem slice_gap_measurable (e : Euc d) (hu : MeasurableSet U) :
    Measurable (fun p : Plane e × ℝ => volume (gap (slice e U p.2) p.1)) := by
  let A : Set ((Plane e × ℝ) × Plane e) := {p | (p.2 : Euc d) + p.1.2 • e ∈ U}
  let C : Set ((Plane e × ℝ) × Plane e) :=
    {p | ((p.2 - p.1.1 : Plane e) : Euc d) + p.1.2 • e ∈ U}
  have ha : MeasurableSet A :=
    (show Continuous (fun p : (Plane e × ℝ) × Plane e =>
      (p.2 : Euc d) + p.1.2 • e) by fun_prop).measurable hu
  have hc : MeasurableSet C :=
    (show Continuous (fun p : (Plane e × ℝ) × Plane e =>
      ((p.2 - p.1.1 : Plane e) : Euc d) + p.1.2 • e) by fun_prop).measurable hu
  exact measurable_measure_prodMk_left ((ha.diff hc).union (hc.diff ha))

theorem slice_tonelli (he : ‖e‖ = 1) (hu : MeasurableSet U) (ν : Measure (Plane e))
    [IsFiniteMeasure ν] :
    (∫⁻ v, volume (gap U (v : Euc d)) ∂ν) =
      ∫⁻ t, ∫⁻ v, volume (gap (slice e U t) v) ∂ν := by
  have h (v : Plane e) : volume (gap U (v : Euc d)) =
      ∫⁻ t, volume (gap (slice e U t) v) := by
    rw [volume_slices he (gap_measurable hu _)]
    simp_rw [gap_slice]
  simp_rw [h]
  exact lintegral_lintegral_swap (slice_gap_measurable e hu).aemeasurable

/-- Apply the BV estimate separately on almost every section. The extended
integral permits sections of infinite perimeter. No choice of section normals
depending measurably on height is needed. -/
theorem axis_gap (B : Domain) {e : Euc B.dim} (he : ‖e‖ = 1)
    (ν : Measure (Plane e)) [IsFiniteMeasure ν] {c : ℝ} (hc : 0 < c)
    (hm : ∀ n : Plane e, ‖n‖ = 1 → Integrable (fun v => |⟪v,n⟫|) ν ∧
      (∫ v, |⟪v,n⟫| ∂ν) ≤ c) :
    (∫⁻ v, volume (gap B.carrier (v : Euc B.dim)) ∂ν) ≤ ENNReal.ofReal c * B.sectionPerimeter e := by
  have hu := B.good.1.measurableSet
  have hf : ∀ᵐ t, volume (slice e B.carrier t) < ⊤ :=
    ae_lt_top (slice_measurable he hu) (by rw [← volume_slices he hu]; exact B.good.2.2.ne)
  rw [slice_tonelli he hu, Domain.sectionPerimeter,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [hf] with t ht
  exact averaged_gap ν (slice_open B.good.1 e t) ht hc hm

end Stacks.SectionBV
end
