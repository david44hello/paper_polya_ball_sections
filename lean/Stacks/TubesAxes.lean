-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.StretchDefs

@[expose] public section

noncomputable section
namespace Stacks.Tubes

open Drum MeasureTheory Set Stretch
open scoped ContDiff ENNReal RealInnerProductSpace

variable {d m : ℕ}

/-- The interval coordinate comes first in the split of the count. -/
def order (hd : 2 ≤ d) : Fin d ≃ Fin 1 ⊕ Fin (d-1) :=
  (finCongr (show d = 1 + (d-1) by omega)).trans finSumFinEquiv.symm

def pole (hd : 2 ≤ d) : Fin d := (order hd).symm (.inl 0)

/-- Extending the parameter by the identity below one keeps an equivalence for all L. -/
def gain (p : Fin d) (L : ℝ) (i : Fin d) : ℝ :=
  if i = p then max 1 L else 1

theorem gain_pos (p : Fin d) (L : ℝ) (i : Fin d) : 0 < gain p L i := by
  unfold gain
  split <;> positivity

def stretch (p : Fin d) (L : ℝ) : Stretch.Map d :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => WithLp.toLp 2 fun i => gain p L i * x i
      invFun := fun y => WithLp.toLp 2 fun i => (gain p L i)⁻¹ * y i
      left_inv := by
        intro x
        ext i
        exact inv_mul_cancel_left₀ (gain_pos p L i).ne' (x i)
      right_inv := by
        intro x
        ext i
        exact mul_inv_cancel_left₀ (gain_pos p L i).ne' (x i)
      map_add' := by
        intro x y
        ext i
        exact mul_add _ _ _
      map_smul' := by
        intro r x
        ext i
        exact mul_left_comm _ _ _ }

variable {p : Fin d} {L : ℝ}

theorem stretch_apply (p : Fin d) (L : ℝ) (x : Euc d) (i : Fin d) :
    stretch p L x i = gain p L i * x i := rfl

theorem stretch_single (p : Fin d) (L : ℝ) (i : Fin d) :
    stretch p L (EuclideanSpace.single i 1) = gain p L i • EuclideanSpace.single i 1 := by
  ext j
  by_cases h : j = i
  · subst j
    simp [stretch_apply]
  · simp [stretch_apply, EuclideanSpace.single, h]

theorem gram_apply (p : Fin d) (L : ℝ) (x : Euc d) (i : Fin d) :
    let T := (stretch p L).toLinearEquiv.toLinearMap
    LinearMap.adjoint T (T x) i = gain p L i ^ 2 * x i := by
  intro T
  have h := T.adjoint_inner_left (EuclideanSpace.single i 1) (T x)
  change ⟪LinearMap.adjoint T (T x), EuclideanSpace.single i 1⟫ =
    ⟪stretch p L x, stretch p L (EuclideanSpace.single i 1)⟫ at h
  rw [stretch_single, real_inner_smul_right] at h
  simpa [EuclideanSpace.inner_single_right, stretch_apply, sq, mul_assoc] using h

/-- Every axis in the finite range is one of the diagonal entries. -/
theorem axis_is_gain (p : Fin d) (L : ℝ) {q : ℕ} (hq : q ≤ d) :
    ∃ i, axis (stretch p L) q = gain p L i := by
  let T := (stretch p L).toLinearEquiv.toLinearMap
  have hn : q - 1 < Module.finrank ℝ (Euc d) := by
    rw [finrank_euclideanSpace_fin]
    have := p.isLt
    omega
  obtain ⟨x, hx⟩ :=
    (T.hasEigenvalue_adjoint_comp_self_sq_singularValues hn).exists_hasEigenvector
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx.2 (by ext i; exact h i)
  have he : LinearMap.adjoint T (T x) = axis (stretch p L) q ^ 2 • x := hx.apply_eq_smul
  have hi' : gain p L i ^ 2 * x i = axis (stretch p L) q ^ 2 * x i :=
    (gram_apply p L x i).symm.trans (congrArg (fun y : Euc d => y i) he)
  exact ⟨i, (sq_eq_sq₀ (axis_pos (Nat.zero_le p.val |>.trans_lt p.isLt) hq _).le (gain_pos _ _ _).le).mp
    (mul_right_cancel₀ hi hi'.symm)⟩

/-- Conversely, each coordinate vector is a right singular vector. -/
theorem gain_is_axis (p : Fin d) (L : ℝ) (i : Fin d) :
    ∃ q, 1 ≤ q ∧ q ≤ d ∧ axis (stretch p L) q = gain p L i := by
  let T := (stretch p L).toLinearEquiv.toLinearMap
  have hv : Module.End.HasEigenvector ((LinearMap.adjoint T).comp T) (gain p L i ^ 2)
      (EuclideanSpace.single i 1) := by
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, by simp⟩
    ext j
    rw [LinearMap.comp_apply, gram_apply]
    by_cases h : j = i
    · subst j
      rfl
    · simp [EuclideanSpace.single, h]
  obtain ⟨j, hj⟩ := T.isSymmetric_adjoint_comp_self.exists_eigenvalues_eq
    finrank_euclideanSpace_fin (Module.End.hasEigenvalue_of_hasEigenvector hv)
  refine ⟨j.val+1, by omega, j.isLt, ?_⟩
  apply (sq_eq_sq₀ (axis_pos (Nat.zero_le p.val |>.trans_lt p.isLt) j.isLt _).le (gain_pos _ _ _).le).mp
  exact (T.sq_singularValues_fin finrank_euclideanSpace_fin j).trans hj

theorem axes (hd : 2 ≤ d) (p : Fin d) (hL : 1 ≤ L) :
    axis (stretch p L) 1 / axis (stretch p L) d = L := by
  obtain ⟨i, hi⟩ := axis_is_gain p L (show 1 ≤ d by omega)
  obtain ⟨j, hj⟩ := axis_is_gain p L (le_refl d)
  obtain ⟨q, hq, _, he⟩ := gain_is_axis p L p
  have : Nontrivial (Fin d) := Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
  obtain ⟨u, hu⟩ := exists_ne p
  obtain ⟨t, _, ht, he'⟩ := gain_is_axis p L u
  have hmax := axis_anti (stretch p L) hq
  have hmin := axis_anti (stretch p L) ht
  rw [he, hi] at hmax
  rw [he', hj] at hmin
  have hlo : gain p L j = 1 := by
    apply le_antisymm (by simpa [gain, hu] using hmin)
    unfold gain
    split <;> simp
  have hhi : gain p L i = L := by
    apply le_antisymm _ (by simpa [gain, max_eq_right hL] using hmax)
    unfold gain
    split <;> simp [hL]
  rw [hi, hj, hlo, hhi, div_one]

theorem stretch_det (p : Fin d) (hL : 1 ≤ L) :
    (stretch p L).toLinearEquiv.toLinearMap.det = L := by
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  let T := (stretch p L).toLinearEquiv.toLinearMap
  have he (i) : T (b i) = gain p L i • b i := by
    simp only [b, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    exact stretch_single p L i
  have hdiag : LinearMap.toMatrix b b T = Matrix.diagonal (gain p L) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [LinearMap.toMatrix_apply, he]
    · simp [LinearMap.toMatrix_apply, he, hij]
  change T.det = L
  rw [← LinearMap.det_toMatrix b, hdiag, Matrix.det_diagonal,
    Finset.prod_eq_single_of_mem p (Finset.mem_univ p) (by
      intro i _ hi
      simp [gain, hi])]
  simp [gain, max_eq_right hL]

theorem stretch_vol (p : Fin d) (hL : 1 ≤ L) (V : Set (Euc d)) :
    vol (stretch p L '' V) = L * vol V := by
  have hp : 0 < L := zero_lt_one.trans_le hL
  unfold vol
  rw [Measure.addHaar_image_continuousLinearEquiv, stretch_det p hL, abs_of_pos hp,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hp.le]

end Stacks.Tubes
end
