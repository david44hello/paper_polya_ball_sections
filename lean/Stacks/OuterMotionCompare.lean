-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.BoxChange
public import Drum.Analysis
public import Stacks.OuterMotionMap

@[expose] public noncomputable section

open Set MeasureTheory Filter Topology
open scoped ContDiff RealInnerProductSpace NNReal

namespace Stacks.Boxes
open Stacks.Stretch Drum

namespace OuterMotion
open Stacks.Infimum

variable {m : ℕ} {X Y : Set (Euc m)} {u : Euc m → ℝ}
  {e : Euc m ≃ₜ Euc m} {a : ℝ}

theorem change_variables (he : ContDiff ℝ ∞ e) (F : Euc m → ℝ) :
    (∫ x, F x) = ∫ z, |(fderiv ℝ e z).det| * F (e z) := by
  have h := integral_image_eq_integral_abs_det_fderiv_smul volume MeasurableSet.univ
    (fun z _ => (he.differentiable (by simp) z).hasFDerivAt.hasFDerivWithinAt)
    e.injective.injOn F
  simpa only [Set.image_univ,e.surjective.range_eq,Measure.restrict_univ,smul_eq_mul] using h

theorem mass_le (he : ContDiff ℝ ∞ e) (hd : ∀ z, distortion a (fderiv ℝ e z))
    (hu : u ∈ testFunctions Y) : mass u ≤ a * mass (u ∘ e) := by
  unfold mass
  rw [change_variables he (fun x => u x ^ 2), ← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun z => mul_nonneg (abs_nonneg _) (sq_nonneg _))
    ((Polytope.square_integrable (hu.1.continuous.comp e.continuous)
      (hu.2.1.comp_homeomorph e)).const_mul _) (.of_forall fun z => ?_)
  exact mul_le_mul_of_nonneg_right (hd z).1 (sq_nonneg _)

theorem energy_le (he : ContDiff ℝ ∞ e) (hd : ∀ z, distortion a (fderiv ℝ e z))
    (hu : u ∈ testFunctions Y) : energy (u ∘ e) ≤ a * energy u := by
  have hi : Integrable (fun z => |(fderiv ℝ e z).det| * gradSq u (e z)) := by
    simp_rw [grad_formula]
    have hj : Continuous (fun z => |(fderiv ℝ e z).det|) :=
      (ContinuousLinearMap.continuous_det.comp (he.continuous_fderiv (by simp))).abs
    have hg : Continuous (fun z => ‖fderiv ℝ u (e z)‖^2) :=
      ((hu.1.continuous_fderiv (by simp)).comp e.continuous).norm.pow 2
    have hs : HasCompactSupport (fun z => ‖fderiv ℝ u (e z)‖^2) :=
      ((hu.2.1.fderiv ℝ).comp_homeomorph e).comp_left
        (g := fun L : Euc m →L[ℝ] ℝ => ‖L‖^2) (by simp)
    exact (hj.mul hg).integrable_of_hasCompactSupport hs.mul_left
  unfold energy
  rw [change_variables he (gradSq u), ← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun z => by rw [grad_formula]; positivity)
    (hi.const_mul _) (.of_forall fun z => ?_)
  dsimp only
  rw [grad_formula,grad_formula,fderiv_comp z (hu.1.differentiable (by simp) _)
    (he.differentiable (by simp) z)]
  calc
    _ ≤ (‖fderiv ℝ u (e z)‖ * ‖fderiv ℝ e z‖)^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.opNorm_comp_le _ _) 2
    _ ≤ ‖fderiv ℝ u (e z)‖^2 * (a * |(fderiv ℝ e z).det|) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (hd z).2 (sq_nonneg _)
    _ = _ := by ring

/-- Pull tests on the larger domain back along the outward map. The
inverse is used only to identify supports and preserve dimension. -/
theorem eig_le (hm : 0 < m) (hy : IsBoundedPosOpen Y)
    (he : ContDiff ℝ ∞ e) (hs : e.symm '' Y ⊆ X)
    (ha : 0 < a) (hd : ∀ z, distortion a (fderiv ℝ e z)) (j : ℕ) :
    dirichletEig0 X j / a^2 ≤ dirichletEig0 Y j := by
  refine le_csInf (eigSet_nonempty hm hy.1 (nonempty_of_measure_ne_zero hy.2.2.ne') j) ?_
  rintro E ⟨W,hw,hr,hq⟩
  have hE := (dirichletEig0_nonneg Y j).trans (Drum.UpperTrial.coreBound W hw hr hq)
  have ht : Trial Y E (j+1) :=
    ⟨W,Module.finite_of_finrank_pos (by omega : 0 < Module.finrank ℝ W),hw,hr,hq⟩
  have ht' : Trial X (E * a^2) (j+1) := by
    refine transfer e.symm he hs ht ?_
    intro v hv hle
    change energy (v ∘ e) ≤ E * a^2 * mass (v ∘ e)
    calc
      _ ≤ a * energy v := energy_le he hd hv
      _ ≤ a * (E * mass v) := mul_le_mul_of_nonneg_left hle ha.le
      _ ≤ a * (E * (a * mass (v ∘ e))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mass_le he hd hv) hE) ha.le
      _ = _ := by ring
  obtain ⟨P,_,hp,hpr,hpq⟩ := ht'
  exact (div_le_iff₀ (sq_pos_of_pos ha)).mpr (Drum.UpperTrial.coreBound P hp hpr hpq)

end OuterMotion
end Stacks.Boxes
