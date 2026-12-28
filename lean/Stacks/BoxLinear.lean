-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.InfimumProducts
public import Stacks.PatchWindows

@[expose] public noncomputable section

open Drum Set MeasureTheory Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace Stacks.Boxes
open Stretch Infimum

variable {d : ℕ} {U : Set (Euc d)} {v : Euc d → ℝ}

theorem grad_formula (v : Euc d → ℝ) (x : Euc d) :
    gradSq v x = ‖fderiv ℝ v x‖^2 := by
  let w := (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ v x)
  have he : InnerProductSpace.toDual ℝ _ w = fderiv ℝ v x :=
    (InnerProductSpace.toDual ℝ _).apply_symm_apply _
  unfold gradSq pd
  rw [← he,(InnerProductSpace.toDual ℝ _).norm_map,EuclideanSpace.real_norm_sq_eq]
  simp [InnerProductSpace.toDual_apply_apply,EuclideanSpace.inner_single_right]

def jac (A : Stretch.Map d) := |A.toContinuousLinearMap.det|

theorem jac_pos (A : Stretch.Map d) : 0 < jac A := by
  exact abs_pos.mpr A.toLinearEquiv.isUnit_det'.ne_zero

theorem test_map (A : Stretch.Map d) (hv : v ∈ testFunctions U) :
    v ∘ A.symm ∈ testFunctions (A '' U) := by
  refine ⟨hv.1.comp A.symm.contDiff, hv.2.1.comp_homeomorph A.symm.toHomeomorph,?_⟩
  rw [A.image_eq_preimage_symm]
  exact (tsupport_comp_subset_preimage v A.symm.continuous).trans (preimage_mono hv.2.2)

theorem move (A : Stretch.Map d) (hU : MeasurableSet U) (f : Euc d → ℝ) :
    (∫ z in A '' U, f z) = jac A * ∫ x in U, f (A x) := by
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hU
    (fun _ _ => A.hasFDerivAt.hasFDerivWithinAt) A.injective.injOn f]
  simp only [smul_eq_mul, integral_const_mul,jac]

theorem volume_map (A : Stretch.Map d) (U : Set (Euc d)) :
    vol (A '' U) = jac A * vol U := Bounded.vol_image A.toContinuousLinearMap U

theorem good_map (A : Stretch.Map d) (hu : IsBoundedPosOpen U) :
    IsBoundedPosOpen (A '' U) := by
  have ho := A.isOpenMap U hu.1
  exact ⟨ho,A.toContinuousLinearMap.lipschitzWith.isBounded_image hu.2.1,
    ho.measure_pos _ ((nonempty_of_measure_ne_zero hu.2.2.ne').image _)⟩

theorem gradient_bound (A : Stretch.Map d) (hv : v ∈ testFunctions U) (x : Euc d) :
    gradSq (v ∘ A.symm) (A x) ≤ ‖A.symm.toContinuousLinearMap‖^2 * gradSq v x := by
  rw [grad_formula,grad_formula,fderiv_comp (A x) (hv.1.differentiable (by simp) _)
    A.symm.differentiableAt,A.symm.fderiv,A.symm_apply_apply,mul_comm,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.opNorm_comp_le _ _) 2

theorem energy_bound (A : Stretch.Map d) (hv : v ∈ testFunctions U) :
    energy (v ∘ A.symm) ≤ jac A * (‖A.symm.toContinuousLinearMap‖^2 * energy v) := by
  have he := move A (U := univ) MeasurableSet.univ (gradSq (v ∘ A.symm))
  rw [Set.image_univ,A.surjective.range_eq,Measure.restrict_univ] at he
  rw [energy, he,energy]
  apply mul_le_mul_of_nonneg_left _ (jac_pos A).le
  rw [← integral_const_mul]
  have hg : ∀ x, 0 ≤ gradSq (v ∘ A.symm) (A x) := fun x => by rw [grad_formula]; positivity
  exact integral_mono_of_nonneg (.of_forall hg)
    ((Polytope.gradSq_integrable hv).const_mul _) (.of_forall (gradient_bound A hv))

theorem clip (A : Stretch.Map d) (hu : IsOpen U) (v : Euc d → ℝ) :
    (∫ x in A '' U, clipSq 1 ((v ∘ A.symm) x)) =
      jac A * ∫ x in U, clipSq 1 (v x) := by
  rw [move A hu.measurableSet]
  simp

end Stacks.Boxes
