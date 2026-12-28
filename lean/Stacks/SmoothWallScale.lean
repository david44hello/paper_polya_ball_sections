-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.SmoothTests

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Packets Stacks.Edges Metric
open scoped ContDiff ENNReal
namespace Stacks.Short
variable {d : ℕ} {σ : ℝ} {P : ℕ → Problem d σ}

open scoped Pointwise
namespace Problem
variable (p : Problem d σ)

def units (hs : 0 < σ) : Euc d ≃ₜ Euc d where
  toFun := p.map
  invFun x := p.length⁻¹ • (x-p.a)
  left_inv := by
    intro z
    simp only [map,add_sub_cancel_left,inv_smul_smul₀ (p.length_pos hs).ne']
  right_inv := by
    intro z
    rw [map,smul_inv_smul₀ (p.length_pos hs).ne']
    abel
  continuous_toFun := p.map_cont
  continuous_invFun := by fun_prop

theorem scaled_measure (hs : 0 < σ) (m : ℕ) :
    Measure.map (p.units hs).symm μH[(m:ℝ)] =
      ENNReal.ofReal (p.length^m) • μH[(m:ℝ)] := by
  ext S hS
  rw [Measure.map_apply (p.units hs).symm.measurable hS,Homeomorph.preimage_symm,
    smul_apply,smul_eq_mul]
  have he : (p.units hs) '' S = (fun z => p.a + z) '' (p.length • S) := by
    rw [show p.length • S = (fun x => p.length • x) '' S from rfl,Set.image_image]
    rfl
  have ha : Isometry (fun z => p.a + z) := Isometry.of_dist_eq fun _ _ => dist_add_left _ _ _
  have hp := p.length_pos hs
  rw [he,ha.hausdorffMeasure_image (.inl (by positivity)),
    Measure.hausdorffMeasure_smul₀ (by positivity) hp.ne',NNReal.rpow_natCast,
    ENNReal.ofReal_pow hp.le]
  have h : ENNReal.ofReal p.length = (↑‖p.length‖₊ : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal,coe_nnNorm,Real.norm_of_nonneg hp.le]
  rw [h,← ENNReal.coe_pow]
  rfl

theorem wall_rescale (hs : 0 < σ) (m : ℕ) :
    (∫ z in frontier p.D, p.ψ z ^ 2 ∂μH[(m:ℝ)]) = p.length^m *
      ∫ x in frontier p.domainInUnits, p.cutoff x ^ 2 ∂μH[(m:ℝ)] := by
  let e := p.units hs
  have he : e.symm ⁻¹' frontier p.domainInUnits = frontier p.D := by
    change e.symm ⁻¹' frontier (e ⁻¹' p.D) = _
    rw [← e.preimage_frontier,← Set.preimage_comp]
    simp
  have h := e.symm.measurableEmbedding.integral_map
    (μ := (μH[(m:ℝ)]).restrict (frontier p.D)) (fun z => p.ψ (e z)^2)
  have hh : Measure.map e.symm ((μH[(m:ℝ)]).restrict (frontier p.D)) =
      ENNReal.ofReal (p.length^m) • (μH[(m:ℝ)]).restrict (frontier p.domainInUnits) := by
    rw [← he,← e.symm.measurableEmbedding.restrict_map,p.scaled_measure hs,Measure.restrict_smul]
  rw [hh,integral_smul_measure,ENNReal.toReal_ofReal (pow_pos (p.length_pos hs) m).le,smul_eq_mul] at h
  simp only [Homeomorph.apply_symm_apply] at h
  exact h.symm

end Problem
end Stacks.Short
