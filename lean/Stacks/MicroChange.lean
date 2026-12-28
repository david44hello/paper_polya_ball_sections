-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.MicroIdentify

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Packets Stacks.FreeWave Metric
open scoped ContDiff RealInnerProductSpace FourierTransform
namespace Stacks.Micro
variable {d : ℕ} {D : Set (Euc d)} {k : ℝ} (S : Patch.Spectrum D k)
    {v : Euc d → ℝ} {w : Euc d} {A : ℝ}

open Stacks.Short Stacks.Polytope Stacks.Billiard
variable {U : ℕ → Set (Euc d)} {q R : ℕ → ℝ}
    (T : ∀ j, Patch.Spectrum (U j) (q j))

variable {E K : Set (Euc d)} {r a b : ℝ}

theorem Close.jac {F : ℕ → Euc d → Euc d} (h : Close F) (hs : ∀ j, ContDiff ℝ ∞ (F j)) :
    ∀ᶠ j in atTop, ∀ x, |(fderiv ℝ (F j) x).det| ≤ 2 := by
  let I := ContinuousLinearMap.id ℝ (Euc d)
  have hd : |I.det| = 1 := by
    change |LinearMap.det (LinearMap.id : Module.End ℝ (Euc d))| = 1
    simp
  have hc : Continuous (fun A : Euc d →L[ℝ] Euc d => |A.det|) :=
    ContinuousLinearMap.continuous_det.abs
  obtain ⟨δ,hδ,hnear⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := I)) 1 one_pos
  filter_upwards [h 1 (δ/2) (half_pos hδ)] with j hj x
  have hm := hj x
  change ‖iteratedFDeriv ℝ 1 (fun z => F j z - id z) x‖ ≤ _ at hm
  rw [norm_iteratedFDeriv_one,fderiv_fun_sub ((hs j).differentiable (by simp) x)
    differentiableAt_id,fderiv_id] at hm
  have ht := hnear (show dist (fderiv ℝ (F j) x) I < δ by
    rw [dist_eq_norm]; exact hm.trans_lt (half_lt_self hδ))
  rw [hd,Real.dist_eq] at ht
  linarith [(le_abs_self _).trans_lt ht]

theorem change_integral (e : Euc d ≃ₜ Euc d) (he : ContDiff ℝ ∞ e.symm)
    (g : Euc d → ℝ) :
    (∫ z, g (e z)) = ∫ x, |(fderiv ℝ e.symm x).det| * g x := by
  have h := integral_image_eq_integral_abs_det_fderiv_smul volume MeasurableSet.univ
    (fun z _ => (he.differentiable (by simp) z).hasFDerivAt.hasFDerivWithinAt)
    e.symm.injective.injOn (fun z => g (e z))
  simpa only [Set.image_univ,e.symm.surjective.range_eq,Measure.restrict_univ,smul_eq_mul,
    e.apply_symm_apply] using h

theorem change_int (e : Euc d ≃ₜ Euc d) (he : ContDiff ℝ ∞ e.symm)
    (hb : ∀ x, |(fderiv ℝ e.symm x).det| ≤ 2) {g : Euc d → ℂ} (hg : Integrable g) :
    Integrable (g ∘ e) := by
  have h := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume MeasurableSet.univ
    (fun z _ => (he.differentiable (by simp) z).hasFDerivAt.hasFDerivWithinAt)
    e.symm.injective.injOn (g ∘ e)
  simp only [Set.image_univ,e.symm.surjective.range_eq,integrableOn_univ,Function.comp_apply,
    e.apply_symm_apply] at h
  exact h.mpr (hg.bdd_smul (φ := fun x => |(fderiv ℝ e.symm x).det|) 2 ((ContinuousLinearMap.continuous_det.comp
    (he.continuous_fderiv (by simp))).abs.aestronglyMeasurable)
    (.of_forall fun x => by rw [Real.norm_eq_abs,abs_abs];exact hb _))

end Stacks.Micro
