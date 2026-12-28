-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.BoxWeyl
public import Stacks.SplitBasis

@[expose] public noncomputable section

open Drum Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace

namespace Stacks.Boxes
open Stretch
variable {p : ℕ}

open Classical in
def diagonal (L : Fin p → ℝ) : Stretch.Map p :=
  if h : ∀ i, 0 < L i then (Splitting.rescale L h).symm else ContinuousLinearEquiv.refl ℝ _

variable {L : Fin p → ℝ}

theorem diagonal_apply (h : ∀ i, 0 < L i) (x : Euc p) (i : Fin p) :
    diagonal L x i = x i * L i := by
  rw [diagonal,dite_eq_left h]
  rfl

theorem diagonal_symm (h : ∀ i, 0 < L i) (x : Euc p) (i : Fin p) :
    (diagonal L).symm x i = x i / L i := by
  rw [diagonal,dite_eq_left h]
  rfl

theorem diagonal_volume (h : ∀ i, 0 < L i) : jac (diagonal L) = ∏ i, L i := by
  let b := (EuclideanSpace.basisFun (Fin p) ℝ).toBasis
  let T := (diagonal L).toLinearEquiv.toLinearMap
  have he (i) : T (b i) = L i • b i := by
    change diagonal L (b i) = _
    ext j
    rw [diagonal_apply h]
    by_cases hij : i = j
    · subst j
      simp [b]
    · simp [b,Ne.symm hij]
  have hdiag : LinearMap.toMatrix b b T = Matrix.diagonal L := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [LinearMap.toMatrix_apply, he]
    · simp [LinearMap.toMatrix_apply, he, hij]
  change |T.det| = _
  rw [← LinearMap.det_toMatrix b,hdiag,Matrix.det_diagonal,abs_of_pos
    (Finset.prod_pos (fun i _ => h i))]

theorem diagonal_inverse {ε : ℝ} (he : 0 < ε) (h : ∀ i, ε⁻¹ ≤ L i) :
    ‖(diagonal L).symm.toContinuousLinearMap‖ ≤ ε := by
  have hp i := (inv_pos.mpr he).trans_le (h i)
  apply ContinuousLinearMap.opNorm_le_bound _ he.le
  intro z
  change ‖(diagonal L).symm z‖ ≤ _
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [diagonal_symm hp,div_eq_mul_inv,mul_comm,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (inv_pos.mpr (hp i)).le
    (inv_le_comm₀ (hp i) he |>.mpr (h i)) 2) (sq_nonneg _)

theorem diagonal_expands {L : ℕ → Fin p → ℝ}
    (h : ∀ i, Tendsto (fun j => L j i) atTop atTop) :
    Expands (fun j => diagonal (L j)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [eventually_all.mpr (fun i => (h i).eventually
    (eventually_ge_atTop (ε/2)⁻¹))] with j hj
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg _)]
  exact (diagonal_inverse (half_pos he) hj).trans_lt (half_lt_self he)

end Stacks.Boxes
