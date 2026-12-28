-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.SectionBVTest

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology Drum Real
open scoped ENNReal ContDiff RealInnerProductSpace

namespace Stacks.SectionBV

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

variable {S : Set F}

/-- The symmetric difference with a translate in the section space. -/
def gap (S : Set F) (v : F) : Set F :=
  (S \ {x | x - v ∈ S}) ∪ ({x | x - v ∈ S} \ S)

omit [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] in
theorem gap_measurable (hs : MeasurableSet S) (v : F) : MeasurableSet (gap S v) := by
  have hv : MeasurableSet {x | x - v ∈ S} := (continuous_id.sub continuous_const).measurable hs
  exact (hs.diff hv).union (hv.diff hs)

/-- Translate the incoming part back onto the set. This recovers both signs
in the scalar test, with no symmetry assumption on the displacement law. -/
theorem gap_jump (hS : MeasurableSet S) (hs : volume S < ⊤) (v : F) :
    volume (gap S v) < ⊤ ∧
      (∫ x in S, jump (S.indicator (fun _ => (1:ℝ))) x v) = (volume (gap S v)).toReal := by
  let M := {x | x - v ∈ S}
  let P := {x | x + v ∈ S}
  have hm : MeasurableSet M := (measurable_id.sub measurable_const) hS
  have hp : MeasurableSet P := (measurable_id.add measurable_const) hS
  have ht : (fun x => x + v) ⁻¹' (M \ S) = S \ P := by
    ext x
    simp [M,P]
  have hin : volume (M \ S) = volume (S \ P) := by
    rw [← ht, measure_preimage_add_right]
  have he : volume (gap S v) = volume (S \ M) + volume (S \ P) := by
    change volume ((S \ M) ∪ (M \ S)) = _
    have hd : Disjoint (S \ M) (M \ S) := disjoint_left.mpr fun _ ha hb => ha.2 hb.1
    rw [measure_union hd (hm.diff hS), hin]
  have hm' : volume (S \ M) < ⊤ := (measure_mono sdiff_subset).trans_lt hs
  have hp' : volume (S \ P) < ⊤ := (measure_mono sdiff_subset).trans_lt hs
  rw [he, ENNReal.toReal_add hm'.ne hp'.ne]
  refine ⟨ENNReal.add_lt_top.mpr ⟨hm',hp'⟩, ?_⟩
  have : IsFiniteMeasure (volume.restrict S) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have hj : ∀ᵐ x ∂volume.restrict S,
      jump (S.indicator (fun _ => (1:ℝ))) x v =
        (S \ M).indicator (fun _ => (1:ℝ)) x + (S \ P).indicator (fun _ => (1:ℝ)) x := by
    filter_upwards [ae_restrict_mem hS] with x hx
    by_cases ha : x - v ∈ S <;> by_cases hb : x + v ∈ S <;>
      norm_num [jump, M, P, hx, ha, hb]
  rw [integral_congr_ae hj, integral_add ((integrable_const _).indicator (hS.diff hm))
    ((integrable_const _).indicator (hS.diff hp)), integral_indicator (hS.diff hm),
    integral_indicator (hS.diff hp), setIntegral_const, setIntegral_const]
  simp only [Measure.real, Measure.restrict_apply (hS.diff hm), Measure.restrict_apply (hS.diff hp),
    inter_eq_left.mpr sdiff_subset, smul_eq_mul, mul_one]

/-- Average translation differences under any finite measure satisfying the
directional moment bound. Infinite perimeter is allowed in this ENNReal form. -/
theorem averaged_gap (ν : Measure F) [IsFiniteMeasure ν] (ho : IsOpen S) (hs : volume S < ⊤)
    {c : ℝ} (hc : 0 < c) (hm : ∀ n : F, ‖n‖ = 1 → Integrable (fun v => |⟪v,n⟫|) ν ∧
      (∫ v, |⟪v,n⟫| ∂ν) ≤ c) :
    (∫⁻ v, volume (gap S v) ∂ν) ≤ ENNReal.ofReal c * Domain.perimeter S := by
  by_cases hp : Domain.perimeter S = ⊤
  · rw [hp, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne']
    exact le_top
  have : IsFiniteMeasure (volume.restrict S) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  let χ := S.indicator (fun _ => (1:ℝ))
  have hχ : Measurable χ := measurable_const.indicator ho.measurableSet
  have hb (x : F) : χ x ∈ Icc (0:ℝ) 1 := by
    by_cases hx : x ∈ S <;> simp [χ, hx]
  let H (p : F × F) := jump χ p.1 p.2
  have hi : Integrable H ((volume.restrict S).prod ν) := by
    refine (integrable_const (2:ℝ)).mono' ?_ (ae_of_all _ fun p => jump_bound hb p.1 p.2)
    exact (show Measurable H by unfold H jump; fun_prop).aestronglyMeasurable
  have he (v : F) : (∫ x in S, H (x,v)) = (volume (gap S v)).toReal :=
    (gap_jump ho.measurableSet hs v).2
  have ha := hi.integral_prod_right
  simp_rw [he] at ha
  have h := indicator_jump_le ν ho hs hp hc hm
  change (∫ p, H p ∂(volume.restrict S).prod ν) ≤ _ at h
  rw [integral_prod_symm _ hi] at h
  simp_rw [he] at h
  have h' := ENNReal.ofReal_le_ofReal h
  rw [ofReal_integral_eq_lintegral_ofReal ha (ae_of_all _ fun _ => ENNReal.toReal_nonneg),
    ENNReal.ofReal_mul hc.le, ENNReal.ofReal_toReal hp] at h'
  simpa only [ENNReal.ofReal_toReal (gap_jump ho.measurableSet hs _).1.ne] using h'

end Stacks.SectionBV
end
