-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.InfimumDiagonal

@[expose] public section

noncomputable section
namespace Stacks.Infimum

open Drum MeasureTheory Filter Set Topology Stacks.Stretch
open scoped ENNReal ContDiff
open Classical

open scoped RealInnerProductSpace

/-!
## The surface term on a fixed scalar stretch

This optional identification uses the linear area formula. The
volume Jacobian cancels and the inverse maps converge in operator
norm. The finiteness of boundary measure follows from smoothness.
-/

variable {d : ℕ} {U : Set (Euc d)} {f : Euc d → ℝ}

/-- Outward normal. A defining function in `Defines` is positive on the inside. -/
def outward (f : Euc d → ℝ) (x : Euc d) : Euc d :=
  ‖gradient f x‖⁻¹ • (-gradient f x)

def wall (d : ℕ) : Measure (Euc d) := μH[((d - 1 : ℕ) : ℝ)]

def factor (d : ℕ) := unitBallVol (d - 1) / 2^(d - 1)

abbrev Operator (d : ℕ) := Euc d →L[ℝ] Euc d

def projectedArea (U : Set (Euc d)) (f : Euc d → ℝ) (T : Operator d) : ℝ :=
  factor d * ∫ x in frontier U, ‖ContinuousLinearMap.adjoint T (outward f x)‖ ∂wall d

/-- The ordinary linear surface area formula, with the Hausdorff normalization
of `Stretch.area`. This is used only to identify the geometric endpoint. -/
def LinearArea (d : ℕ) : Prop :=
  ∀ U : Set (Euc d), Smooth U → ∀ f, Defines U f → ∀ A : Stretch.Map d,
    area (A '' U) = |LinearMap.det A.toLinearEquiv.toLinearMap| *
      projectedArea U f A.symm.toContinuousLinearMap

theorem outward_norm_le (f : Euc d → ℝ) (x : Euc d) : ‖outward f x‖ ≤ 1 := by
  by_cases h : gradient f x = 0
  · simp [outward, h]
  simp [outward, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

theorem outward_measurable (hf : Defines U f) : Measurable (outward f) := by
  have hg : Continuous (gradient f) :=
    (InnerProductSpace.toDual ℝ _).symm.continuous.comp (hf.1.continuous_fderiv (by simp))
  exact hg.norm.measurable.inv.smul hg.neg.measurable

theorem wall_finite (hu : Smooth U) (hd : 2 ≤ d) : wall d (frontier U) < ⊤ := by
  cases d with
  | zero => omega
  | succ n => exact Slabs.surface_finite hu

theorem projectedArea_continuous (hd : 2 ≤ d) (hu : Smooth U) (hf : Defines U f) :
    Continuous (projectedArea U f) := by
  apply continuous_iff_continuousAt.mpr
  intro T
  apply tendsto_const_nhds.mul
  let L := fun (S : Operator d) (x : Euc d) => ‖ContinuousLinearMap.adjoint S (outward f x)‖
  apply tendsto_integral_filter_of_dominated_convergence (F := L)
    (fun _ => ‖T‖ + 1)
  · exact Eventually.of_forall fun S =>
      ((ContinuousLinearMap.adjoint S).continuous.measurable.comp
        (outward_measurable hf)).norm.aestronglyMeasurable
  · filter_upwards [(continuousAt_id.norm (a := T)).tendsto.eventually_lt_const (lt_add_one ‖T‖)]
      with S hs
    exact Eventually.of_forall fun x => by
      dsimp only [L]
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      apply ((ContinuousLinearMap.adjoint S).le_opNorm _).trans
      rw [LinearIsometryEquiv.norm_map]
      exact (mul_le_of_le_one_right (norm_nonneg _) (outward_norm_le _ _)).trans hs.le
  · exact integrableOn_const (wall_finite hu hd).ne
  · exact Eventually.of_forall fun x =>
      (ContinuousLinearMap.adjoint.continuous.continuousAt.clm_apply
        continuousAt_const).norm

theorem volume_change (A : Stretch.Map d) (U : Set (Euc d)) :
    vol (A '' U) = |LinearMap.det A.toLinearEquiv.toLinearMap| * vol U := by
  change (volume (A.toLinearEquiv.toLinearMap '' U)).toReal = _
  rw [Measure.addHaar_image_linearMap, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
  rfl

theorem area_ratio (ar : LinearArea d) (hu : Smooth U) (hf : Defines U f)
    (A : Stretch.Map d) :
    area (A '' U) / vol (A '' U) = projectedArea U f A.symm.toContinuousLinearMap / vol U := by
  have hp : LinearMap.det A.toLinearEquiv.toLinearMap ≠ 0 :=
    A.toLinearEquiv.isUnit_det'.ne_zero
  rw [ar _ hu _ hf, volume_change, mul_div_mul_left _ _ (abs_ne_zero.mpr hp)]

/-- The inverse map in the limit acts by the inverse finite stretch
on the first block, by zero on the second, and then by the chart rotation. -/
def shortBlock (F : Frame d) : Operator d :=
  F.chart.toContinuousLinearMap.comp
    (((ContinuousLinearMap.fst ℝ (Euc F.m) (Euc F.p)).prod 0).comp
      (coords F.dim).toContinuousLinearMap)

def longBlock (F : Frame d) : Operator d :=
  F.chart.toContinuousLinearMap.comp
    (((0 : Euc F.m × Euc F.p →L[ℝ] Euc F.m).prod
      (ContinuousLinearMap.snd ℝ (Euc F.m) (Euc F.p))).comp
      (coords F.dim).toContinuousLinearMap)

theorem inverse_decomposition (F : Frame d) {r : ℝ} (hr : 0 < r) :
    (stretch F r hr).symm.toContinuousLinearMap = shortBlock F + r⁻¹ • longBlock F := by
  refine ContinuousLinearMap.ext fun z => ?_
  change F.chart ((coords F.dim z).1, r⁻¹ • (coords F.dim z).2) =
    F.chart ((coords F.dim z).1, 0) + r⁻¹ • F.chart (0, (coords F.dim z).2)
  rw [← map_smul, ← map_add]
  simp

theorem shortBlock_norm (F : Frame d) (z : Euc d) :
    ‖shortBlock F z‖ ^ 2 = ∑ i, ((coords F.dim z).1 i / F.B i)^2 := by
  change ‖F.chart ((coords F.dim z).1, 0)‖ ^ 2 = _
  rw [F.metric, norm_zero, zero_pow (by decide), add_zero]

/-- The edge expression with surface measure written in the normalization
used by `area`. The adjoint projects the exterior normal onto the finite
directions, with multipliers 1/B. -/
def edge (F : Frame d) (U : Set (Euc d)) (f : Euc d → ℝ) :=
  c (d - 1) / 4 * (projectedArea U f (shortBlock F) / vol U)

theorem edge_limit (ar : LinearArea d) (F : Frame d) (hu : Smooth U) (hf : Defines U f)
    {r k : ℕ → ℝ} (hr : ∀ j, 0 < r j) (hk : ∀ j, 0 < k j) (ht : Tendsto r atTop atTop) :
    Tendsto (fun j => (scalar F hu.1 (hk j) (r j) (hr j)).boundaryCoeff) atTop
      (𝓝 (edge F U f)) := by
  have hl : Tendsto (fun j => (stretch F (r j) (hr j)).symm.toContinuousLinearMap)
      atTop (𝓝 (shortBlock F)) := by
    simp only [inverse_decomposition]
    have heq : shortBlock F + (0 : ℝ) • longBlock F = shortBlock F := by
      ext x
      simp
    have h := (tendsto_const_nhds (x := shortBlock F)).add
      (ht.inv_tendsto_atTop.smul (tendsto_const_nhds (x := longBlock F)))
    rw [heq] at h
    exact h
  have ha := (projectedArea_continuous (dim_ge F) hu hf).continuousAt.tendsto.comp hl
  refine ((ha.div_const (vol U)).const_mul (c (d - 1)/4)).congr' ?_
  filter_upwards [eventually_all.mpr (fun i => tendsto_atTop.mp ht (F.B i))] with j hj
  rw [Test.boundaryCoeff, scalar_short _ _ _ _ hj, one_mul, Function.comp_apply, ← area_ratio ar hu hf]
  rfl

end Stacks.Infimum
end
