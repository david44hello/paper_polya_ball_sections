-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.StretchSpectral
public import Stacks.Ellipsoid

@[expose] public section

noncomputable section

namespace Stacks.Axes

open Drum Stretch Ellipsoid
open scoped RealInnerProductSpace

variable {d : ℕ}

/-- An increasing eigenvalue list read off from any eigenbasis agrees with
the ordered spectrum. The characteristic polynomial retains multiplicities
even when the basis vectors are not normalized. -/
theorem eigenvalues_of_basis {G : Module.End ℝ (Euc d)} (hG : G.IsSymmetric)
    (b : Module.Basis (Fin d) ℝ (Euc d)) (μ : Fin d → ℝ) (hm : Monotone μ)
    (he : ∀ i, G (b i) = μ i • b i) : eigenvalues hG = μ := by
  have hdiag : LinearMap.toMatrix b b G = Matrix.diagonal μ := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [LinearMap.toMatrix_apply, he]
    · simp [LinearMap.toMatrix_apply, he, hij]
  have hr : G.charpoly.roots = Finset.univ.val.map μ := by
    rw [← G.charpoly_toMatrix b, hdiag, Matrix.charpoly_diagonal,
      Polynomial.roots_prod _ _ (by simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero])]
    simp
  have hp : (List.ofFn (hG.eigenvalues finrank_euclideanSpace_fin)).Perm (List.ofFn μ) := by
    apply Multiset.coe_eq_coe.mp
    rw [hG.roots_charpoly_eq_eigenvalues finrank_euclideanSpace_fin,
      Fin.univ_val_map, Fin.univ_val_map] at hr
    exact hr
  have hp' : (List.ofFn (eigenvalues hG)).Perm (List.ofFn μ) :=
    (Fin.revPerm.ofFn_comp_perm (hG.eigenvalues finrank_euclideanSpace_fin)).trans hp
  exact List.ofFn_injective (hp'.eq_of_pairwise'
    (eigenvalues_mono hG).sortedLE_ofFn.pairwise hm.sortedLE_ofFn.pairwise)

/-- The defining form of the image of the ball has operator
`(T⁻¹)† ∘ T⁻¹`. -/
theorem imageForm_operator (T : Euc d ≃ₗ[ℝ] Euc d) :
    formOperator (imageForm T) =
      (LinearMap.adjoint T.symm.toLinearMap).comp T.symm.toLinearMap := by
  refine LinearMap.ext fun x => ext_inner_right ℝ fun y => ?_
  rw [inner_formOperator, imageForm, QuadraticMap.associated, QuadraticMap.associated_comp,
    QuadraticMap.associated_left_inverse ℝ (B₁ := innerₗ (Euc d)) (fun u v => real_inner_comm v u),
    LinearMap.comp_apply, LinearMap.adjoint_inner_left]
  rfl

/-- A right singular vector is carried by `T` to a principal direction of
the image form, with the reciprocal eigenvalue. -/
theorem imageForm_eigenvector (T : Euc d ≃ₗ[ℝ] Euc d) (v : Euc d)
    {μ : ℝ} (hμ : 0 < μ)
    (hv : (LinearMap.adjoint T.toLinearMap).comp T.toLinearMap v = μ • v) :
    formOperator (imageForm T) (T v) = μ⁻¹ • T v := by
  refine ext_inner_right ℝ fun z => ?_
  obtain ⟨w, rfl⟩ := T.surjective z
  have h : ⟪T v, T w⟫ = μ * ⟪v, w⟫ := by
    change ⟪T.toLinearMap v, T.toLinearMap w⟫ = _
    rw [← LinearMap.adjoint_inner_left, ← LinearMap.comp_apply, hv, real_inner_smul_left]
  rw [imageForm_operator, LinearMap.comp_apply, LinearMap.adjoint_inner_left,
    real_inner_smul_left, h, inv_mul_cancel_left₀ hμ.ne']
  simp

/-- The singular values are listed from largest to smallest, starting at
one. Their reciprocal squares are already in increasing order. -/
theorem imageForm_eigenvalues (A : Stretch.Map d) :
    eigenvalues (formOperator_symmetric (imageForm A.toLinearEquiv)) =
      fun i : Fin d => (axis A (i.val + 1) ^ 2)⁻¹ := by
  let T := A.toLinearEquiv
  have hG := T.toLinearMap.isSymmetric_adjoint_comp_self
  let b := hG.eigenvectorBasis finrank_euclideanSpace_fin
  have hp (i : Fin d) : 0 < axis A (i.val + 1) :=
    axis_pos (lt_of_le_of_lt (Nat.zero_le _) i.isLt) i.isLt A
  apply eigenvalues_of_basis _ (b.toBasis.map T)
  · intro i j hij
    exact inv_anti₀ (sq_pos_of_pos (hp j))
      (pow_le_pow_left₀ (hp j).le (axis_anti A (Nat.add_le_add_right hij 1)) 2)
  · intro i
    rw [Module.Basis.map_apply]
    apply imageForm_eigenvector T _ (sq_pos_of_pos (hp i))
    change _ = (T.toLinearMap.singularValues i.val ^ 2) • _
    rw [T.toLinearMap.sq_singularValues_fin finrank_euclideanSpace_fin i]
    exact hG.apply_eigenvectorBasis finrank_euclideanSpace_fin i

/-- Equality at the two ends of the middle block forces equality throughout. -/
theorem imageForm_middle (hd : 3 ≤ d) (A : Stretch.Map d)
    (hm : axis A 2 = axis A (d - 1)) :
    MiddleEqual hd (eigenvalues (formOperator_symmetric (imageForm A.toLinearEquiv))) := by
  rw [imageForm_eigenvalues]
  intro i hi hi'
  have he : axis A (i.val + 1) = axis A 2 := by
    apply le_antisymm (axis_anti A (by omega))
    rw [hm]
    exact axis_anti A (by omega)
  change (axis A (i.val + 1) ^ 2)⁻¹ = (axis A 2 ^ 2)⁻¹
  rw [he]

/-- Both geometric hypotheses of Theorem 1.1 for an arbitrary translate
of the stretched ball with equal intermediate axes. -/
theorem affine_image_geometry (hd : 3 ≤ d) (A : Stretch.Map d)
    (hm : axis A 2 = axis A (d - 1)) (z : Euc d) :
    let U := (fun v => A v + z) '' ball d
    IsFiniteVolOpen U ∧ BallSections U := by
  change IsFiniteVolOpen ((fun v => A.toLinearEquiv v + z) '' Metric.ball 0 1) ∧
    BallSections ((fun v => A.toLinearEquiv v + z) '' Metric.ball 0 1)
  rw [affine_image_eq]
  exact formEllipsoid_geometry hd (imageForm_posDef _) (imageForm_middle hd A hm) z

/-- The limiting domain in the bounded stretch case of Corollary A8.1
has parallel ball sections. No normalization of the shortest axis is needed. -/
theorem test_geometry (hd : 3 ≤ d) (x : Test d) (hu : x.U = ball d) (hm : x.middle = 1) :
    IsFiniteVolOpen x.D ∧ BallSections x.D := by
  have haxis : axis x.A 2 = axis x.A (d - 1) :=
    (div_eq_one_iff_eq (axis_pos (by omega) (by omega) x.A).ne').mp hm
  rw [Test.D, hu]
  simpa only [add_zero] using affine_image_geometry hd x.A haxis 0

/-- The finite positive frequency case of Corollary A8.1 for the limiting
ellipsoid. The sole analytic input is the closed count in Theorem 1.1. -/
theorem roundSections (hd : 3 ≤ d) (counting : BallSectionCounting d) :
    Stretch.RoundSections d := by
  intro x hu hm
  obtain ⟨hv, hs⟩ := test_geometry hd x hu hm
  have h := counting (by omega) x.D hv hs (x.k ^ 2) (sq_pos_of_pos x.hk)
  rw [weylTerm, ← Real.rpow_natCast_mul x.hk.le, Nat.cast_ofNat,
    show (2 : ℝ) * ((d : ℝ) / 2) = d by ring, Real.rpow_natCast] at h
  exact h

end Stacks.Axes
end
