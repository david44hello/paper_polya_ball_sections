-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core

@[expose] public section

noncomputable section

open Drum MeasureTheory Set Real
open scoped ENNReal ContDiff

namespace Stacks.Iso

variable {d : ℕ} {g : Euc d → Euc d} {u : Euc d → ℝ}

/-- The divergence appearing in the definition of distributional perimeter. -/
def divergence (g : Euc d → Euc d) (x : Euc d) : ℝ :=
  LinearMap.trace ℝ (Euc d) (fderiv ℝ g x).toLinearMap

theorem divergence_eq (hg : ContDiff ℝ 1 g) (x : Euc d) :
    divergence g x = ∑ i, pd i (fun y => g y i) x := by
  rw [divergence, LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin d) ℝ).toBasis,
    Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  have he : fderiv ℝ (fun y => g y i) x = (EuclideanSpace.proj i).comp (fderiv ℝ g x) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x
      ((hg.differentiable one_ne_zero) x).hasFDerivAt).fderiv
  rw [pd, he]
  rfl

theorem coord_smooth (hg : ContDiff ℝ 1 g) (i : Fin d) :
    ContDiff ℝ 1 (fun x => g x i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hg

theorem coord_support (hc : HasCompactSupport g) (i : Fin d) :
    HasCompactSupport (fun x => g x i) :=
  hc.comp_left (g := EuclideanSpace.proj i) (map_zero _)

theorem pd_continuous (hu : ContDiff ℝ 1 u) (i : Fin d) : Continuous (pd i u) :=
  (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).continuous.comp
    (hu.continuous_fderiv one_ne_zero)

theorem gradSq_continuous (hu : ContDiff ℝ 1 u) : Continuous (gradSq u) := by
  apply continuous_finsetSum
  exact fun i _ => (pd_continuous hu i).pow 2

theorem divergence_integrable (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) :
    Integrable (divergence g) := by
  rw [show divergence g = _ from funext (divergence_eq hg)]
  refine integrable_finsetSum _ fun i _ => ?_
  exact (pd_continuous (coord_smooth hg i) i).integrable_of_hasCompactSupport
    ((coord_support hc i).fderiv_apply ℝ (EuclideanSpace.single i 1))

/-- Integration by parts in each Euclidean coordinate. Only the vector
field has to be compactly supported. -/
theorem integrate_divergence (hu : ContDiff ℝ 1 u)
    (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) :
    (∫ x, u x * divergence g x) = -∫ x, ∑ i, pd i u x * g x i := by
  have h₁ (i : Fin d) : Integrable (fun x => u x * pd i (fun y => g y i) x) :=
    (hu.continuous.mul (pd_continuous (coord_smooth hg i) i)).integrable_of_hasCompactSupport
      ((coord_support hc i).fderiv_apply ℝ (EuclideanSpace.single i 1)).mul_left
  have h₂ (i : Fin d) : Integrable (fun x => pd i u x * g x i) :=
    ((pd_continuous hu i).mul (coord_smooth hg i).continuous).integrable_of_hasCompactSupport
      (coord_support hc i).mul_left
  have h₃ (i : Fin d) : Integrable (fun x => u x * g x i) :=
    (hu.continuous.mul (coord_smooth hg i).continuous).integrable_of_hasCompactSupport
      (coord_support hc i).mul_left
  simp_rw [divergence_eq hg, Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => h₁ i), integral_finsetSum _ (fun i _ => h₂ i),
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (h₂ i) (h₁ i) (h₃ i) (fun x _ => hu.differentiable one_ne_zero x)
    (fun x _ => (coord_smooth hg i).differentiable one_ne_zero x)

theorem gradient_pairing (u : Euc d → ℝ) (x y : Euc d) (hy : ‖y‖ ≤ 1) :
    |∑ i, pd i u x * y i| ≤ √(gradSq u x) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp_rw [abs_mul]
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => |pd i u x|) (fun i => |y i|)
  simp only [sq_abs, ← EuclideanSpace.real_norm_sq_eq y, sqrt_sq (norm_nonneg y)] at h
  exact h.trans (mul_le_of_le_one_right (sqrt_nonneg _) hy)

/-- Bound each distributional test by the L¹ norm of the smooth gradient. -/
theorem divergence_bound (hu : ContDiff ℝ 1 u)
    (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) (h₁ : ∀ x, ‖g x‖ ≤ 1) :
    ENNReal.ofReal (∫ x, u x * divergence g x) ≤ ∫⁻ x, ENNReal.ofReal (√(gradSq u x)) := by
  rw [integrate_divergence hu hg hc]
  refine (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans ?_
  rw [abs_neg, ← Real.norm_eq_abs, ofReal_norm]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun x => ?_)
  rw [← ofReal_norm, Real.norm_eq_abs]
  exact ENNReal.ofReal_le_ofReal (gradient_pairing u x (g x) (h₁ x))

end Stacks.Iso
