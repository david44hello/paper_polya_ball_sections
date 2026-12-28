-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.Thin
public import Drum.Proofs.GaussianShift
public import Stacks.SectionBVMoment
public import Stacks.SectionBVSlices

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology Drum Real
open scoped ENNReal ContDiff RealInnerProductSpace

namespace Stacks.SectionBV

/-! ## The fixed-axis translation estimate of Section B8

For a smooth scalar test f in [0,1], integrate the vector
`(f (x - t • v) - f (x + t • v)) • v` over t in [0,1] and the displacement v.
Its norm is bounded by the largest absolute first moment of a unit projection.
Its divergence integrates both segment derivatives, giving the average of
`2 * f x - f (x + v) - f (x - v)`.

`averaged_gap` passes from these tests to the indicator in the divergence
definition of perimeter. `axis_gap` integrates the result in height. Finally
`projection_moment` and the companion's `shift_average` identify the constant
and the Fourier integral for the projected Gaussian at exponential time. -/

open Drum.GaussianShift

variable {d : ℕ} {e : Euc d}

/-- Realize the scaled displacement as a vector in the actual section space. -/
def displacement (e : Euc d) (r : ℝ) (z : Euc d) : Plane e :=
  (ℝ ∙ e)ᗮ.orthogonalProjectionOnto (r • z)

theorem displacement_continuous (e : Euc d) (r : ℝ) : Continuous (displacement e r) :=
  (ℝ ∙ e)ᗮ.orthogonalProjectionOnto.continuous.comp
    (show Continuous (fun z : Euc d => r • z) by fun_prop)

theorem displacement_ae (he : ‖e‖ = 1) (r : ℝ) :
    ∀ᵐ z ∂law e, (displacement e r z : Euc d) = r • z := by
  filter_upwards [perpendicular he] with z hz
  exact Submodule.starProjection_eq_self_iff.mpr
    (Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (by
      rw [real_inner_smul_left, hz, mul_zero]))

theorem displacement_moment {r : ℝ} (hr : 0 < r) (n : Plane e) (hn : ‖n‖ = 1) :
    Integrable (fun v => |⟪v,n⟫|) ((law e).map (displacement e r)) ∧
      (∫ v, |⟪v,n⟫| ∂(law e).map (displacement e r)) = r * √(scale d) := by
  have h : (∫ v, |⟪v,n⟫| ∂(law e).map (displacement e r)) = r * √(scale d) := by
    rw [integral_map_of_stronglyMeasurable (displacement_continuous e r).measurable
      (show Continuous (fun v => |⟪v,n⟫|) by fun_prop).stronglyMeasurable]
    have hperp : ⟪(n : Euc d),e⟫ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp n.property
    simp_rw [displacement, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
      real_inner_smul_left, abs_mul, abs_of_pos hr]
    rw [integral_const_mul, projection_moment (show ‖(n : Euc d)‖ = 1 from hn) hperp]
  refine ⟨?_, h⟩
  by_contra hi
  rw [integral_undef hi] at h
  exact (mul_pos hr (sqrt_pos.mpr (scale_pos d))).ne h

theorem gap_volume_measurable {U : Set (Euc d)} (hu : MeasurableSet U) :
    Measurable (fun v => volume (gap U v)) := by
  let A : Set (Euc d × Euc d) := {p | p.2 ∈ U}
  let C : Set (Euc d × Euc d) := {p | p.2 - p.1 ∈ U}
  have ha : MeasurableSet A := measurable_snd hu
  have hc : MeasurableSet C := (measurable_snd.sub measurable_fst) hu
  exact measurable_measure_prodMk_left ((ha.diff hc).union (hc.diff ha))

/-- The companion's Fourier identity in the extended volume units used in slicing. -/
theorem shift_average_volume {U : Set (Euc d)} (ho : IsOpen U) (hs : volume U < ⊤)
    (he : ‖e‖ = 1) (r : ℝ) :
    ENNReal.ofReal (2 * ceB U e r) =
      ∫⁻ v, volume (gap U (v : Euc d)) ∂(law e).map (displacement e r) := by
  obtain ⟨_,hi,h⟩ := GaussianShift.shift_average ho hs he r
  have hm : Measurable (fun v : Plane e => volume (gap U (v : Euc d))) :=
    (gap_volume_measurable ho.measurableSet).comp continuous_subtypeVal.measurable
  rw [h, ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => ENNReal.toReal_nonneg),
    lintegral_map hm (displacement_continuous e r).measurable]
  apply lintegral_congr_ae
  filter_upwards [displacement_ae he r] with z hz
  rw [hz]
  exact ENNReal.ofReal_toReal (gap_jump ho.measurableSet hs (r • z)).1.ne

/-- The fixed-axis translation bound with the section perimeter of Section B8. -/
theorem ceB_bound (B : Domain) (hq : 2 ≤ B.dim) (e : Euc B.dim) (he : ‖e‖ = 1)
    (hf : B.sectionPerimeter e ≠ ⊤) (r : ℝ) (hr : 0 < r) :
    ceB B.carrier e r ≤ (1/2:ℝ) * r * Real.sqrt (((B.dim:ℝ)+2)/12) *
      (B.sectionPerimeter e).toReal := by
  let c := r * √(scale B.dim)
  have hdim : (2:ℝ) ≤ B.dim := by exact_mod_cast hq
  have hc : 0 < c := mul_pos hr (sqrt_pos.mpr (by unfold scale; linarith only [hdim]))
  have h : ENNReal.ofReal (2 * ceB B.carrier e r) ≤ ENNReal.ofReal c * B.sectionPerimeter e := by
    rw [shift_average_volume B.good.1 B.good.2.2 he]
    apply axis_gap B he _ hc
    intro n hn
    obtain ⟨hi,hm⟩ := displacement_moment hr n hn
    exact ⟨hi, hm.le⟩
  have h' := (ENNReal.ofReal_le_iff_le_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf)).mp h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le] at h'
  change _ ≤ 1 / 2 * r * √(scale B.dim) * _
  unfold c at h'
  linarith only [h']

end Stacks.SectionBV
end
