-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.EllipsoidRotation

@[expose] public section

noncomputable section

namespace Stacks.Ellipsoid

open Drum MeasureTheory
open scoped RealInnerProductSpace

variable {d : ℕ}

/-- The self-adjoint operator of a real quadratic form, obtained from its
associated symmetric bilinear form by Euclidean duality. -/
def formOperator (Q : QuadraticForm ℝ (Euc d)) : Module.End ℝ (Euc d) :=
  let dual : Euc d ≃ₗ[ℝ] Euc d →ₗ[ℝ] ℝ :=
    (InnerProductSpace.toDual ℝ (Euc d)).toLinearEquiv ≪≫ₗ LinearMap.toContinuousLinearMap.symm
  dual.symm.toLinearMap.comp (QuadraticMap.associated Q)

theorem inner_formOperator (Q : QuadraticForm ℝ (Euc d)) (x y : Euc d) :
    ⟪formOperator Q x, y⟫ = QuadraticMap.associated Q x y := by
  change ⟪(InnerProductSpace.toDual ℝ (Euc d)).symm
    (LinearMap.toContinuousLinearMap (QuadraticMap.associated Q x)), y⟫ = _
  exact InnerProductSpace.toDual_symm_apply

theorem formOperator_symmetric (Q : QuadraticForm ℝ (Euc d)) :
    (formOperator Q).IsSymmetric := by
  intro x y
  rw [real_inner_comm (formOperator Q y) x, inner_formOperator, inner_formOperator]
  exact QuadraticMap.associated_isSymm ℝ Q x y

theorem formOperator_diagonal (Q : QuadraticForm ℝ (Euc d)) (x : Euc d) :
    ⟪formOperator Q x, x⟫ = Q x := by
  rw [inner_formOperator]
  exact QuadraticMap.associated_eq_self_apply ℝ Q x

theorem formOperator_positive {Q : QuadraticForm ℝ (Euc d)} (hQ : Q.PosDef) :
    PositiveDefinite (formOperator Q) := by
  intro x hx
  rw [formOperator_diagonal]
  exact hQ x hx

/-- The sublevel set `{x | Q (x - z) < 1}` of a translated quadratic form. It is an open ellipsoid when `Q.PosDef` holds. -/
def formEllipsoid (Q : QuadraticForm ℝ (Euc d)) (z : Euc d) : Set (Euc d) :=
  {x | Q (x - z) < 1}

theorem formEllipsoid_eq (Q : QuadraticForm ℝ (Euc d)) (z : Euc d) :
    formEllipsoid Q z = ellipsoid (formOperator Q) z := by
  ext x
  simp only [formEllipsoid, ellipsoid, Set.mem_ofPred_eq, formOperator_diagonal]

/-- One unit vector works simultaneously for every translate and every height. -/
theorem formEllipsoid_all_slices (hd : 3 ≤ d) {Q : QuadraticForm ℝ (Euc d)}
    (hQ : Q.PosDef) (hm : MiddleEqual hd (eigenvalues (formOperator_symmetric Q))) :
    ∃ e : Euc d, ‖e‖ = 1 ∧ ∀ z : Euc d, ∀ t : ℝ,
      EmptyOrBall {y : (ℝ ∙ e)ᗮ | Q (t • e + (y : Euc d) - z) < 1} := by
  let hA := formOperator_symmetric Q
  refine ⟨slicingDirection hd hA, norm_slicingDirection hd hA, fun z t => ?_⟩
  change EmptyOrBall (slice (formEllipsoid Q z) (slicingDirection hd hA) t)
  rw [formEllipsoid_eq]
  exact all_slices hd hA (formOperator_positive hQ) hm z t

/-- All geometric hypotheses of Theorem 1.1, for the quadratic form as given. -/
theorem formEllipsoid_geometry (hd : 3 ≤ d) {Q : QuadraticForm ℝ (Euc d)} (hQ : Q.PosDef)
    (hm : MiddleEqual hd (eigenvalues (formOperator_symmetric Q))) (z : Euc d) :
    IsFiniteVolOpen (formEllipsoid Q z) ∧ BallSections (formEllipsoid Q z) := by
  rw [formEllipsoid_eq]
  exact ⟨finiteVolOpen_ellipsoid (formOperator_symmetric Q) (formOperator_positive hQ)
    (by omega) z, ballSections_ellipsoid hd (formOperator_symmetric Q)
    (formOperator_positive hQ) hm z⟩

/-- Pull the Euclidean squared norm back by the inverse linear map. -/
def imageForm (T : Euc d ≃ₗ[ℝ] Euc d) : QuadraticForm ℝ (Euc d) :=
  (LinearMap.BilinMap.toQuadraticMap (innerₗ (Euc d))).comp T.symm.toLinearMap

theorem imageForm_apply (T : Euc d ≃ₗ[ℝ] Euc d) (x : Euc d) :
    imageForm T x = ‖T.symm x‖ ^ 2 :=
  real_inner_self_eq_norm_sq (T.symm x)

theorem imageForm_posDef (T : Euc d ≃ₗ[ℝ] Euc d) : (imageForm T).PosDef := by
  intro x hx
  rw [imageForm_apply]
  exact sq_pos_of_pos (norm_pos_iff.mpr (T.symm.map_ne_zero_iff.mpr hx))

/-- This description includes every translated invertible linear image of the
open unit ball, allowing arbitrary rotations, shears and axis lengths. -/
theorem affine_image_eq (T : Euc d ≃ₗ[ℝ] Euc d) (z : Euc d) :
    (fun x => T x + z) '' Metric.ball (0 : Euc d) 1 = formEllipsoid (imageForm T) z := by
  have hball (v : Euc d) : v ∈ Metric.ball (0 : Euc d) 1 ↔ ‖v‖ ^ 2 < 1 := by
    rw [Metric.mem_ball, dist_zero_right, ← Real.lt_sqrt (norm_nonneg _), Real.sqrt_one]
  ext x
  simp only [Set.mem_image, hball, formEllipsoid, Set.mem_ofPred_eq, imageForm_apply]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro hx
    exact ⟨T.symm (x - z), hx, by simp⟩

theorem affine_image_geometry_three (T : Euc 3 ≃ₗ[ℝ] Euc 3) (z : Euc 3) :
    let U := (fun x => T x + z) '' Metric.ball (0 : Euc 3) 1
    IsFiniteVolOpen U ∧ BallSections U := by
  dsimp only
  rw [affine_image_eq]
  exact formEllipsoid_geometry (by decide) (imageForm_posDef T) (middleEqual_three _) z

end Stacks.Ellipsoid
end
