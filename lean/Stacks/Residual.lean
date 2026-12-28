-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.Means
public import Stacks.Counting
public import Drum.Proofs.Scale

@[expose] public noncomputable section
open Drum MeasureTheory Set
namespace Stacks
namespace Domain

variable (A : Domain)

/-- Finite list of modes with strictly positive residual energy. At the energy
itself the other factor has no zero eigenvalue. -/
def active (E : ℝ) : Finset ℕ := by
  classical
  exact (finite_spectrum A.hd A.good E).toFinset.filter
    (fun j => dirichletEig0 A.carrier j < E)

theorem mem_active {j : ℕ} {E : ℝ} :
    j ∈ A.active E ↔ dirichletEig0 A.carrier j < E := by
  classical
  simp only [active, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  exact ⟨And.right, fun h => ⟨h.le, h⟩⟩

def leftOver (E : ℝ) (j : ℕ) : ℝ := E - dirichletEig0 A.carrier j

theorem leftOver_bounds {E : ℝ} {j : ℕ} (hj : j ∈ A.active E) :
    0 < A.leftOver E j ∧ A.leftOver E j ≤ E := by
  exact ⟨sub_pos.mpr ((A.mem_active).mp hj), sub_le_self _ (dirichletEig0_nonneg _ _)⟩

/-- Riesz sum over the positive residuals. The order zero version is a
one-sided estimate, since the count additionally sees modes at equality. -/
theorem sum_leftOver {E γ : ℝ} (hγ : 0 ≤ γ) :
    ∑ j ∈ A.active E, (A.leftOver E j)^γ ≤ riesz A.carrier γ E := by
  classical
  have hne := A.inhabited_set.ne_empty
  rcases hγ.eq_or_lt with rfl | hγ
  · simp only [riesz, ite_true, Real.rpow_zero, Finset.sum_const, nsmul_eq_mul, mul_one,
      dirichletCount, ite_eq_right hne]
    apply Nat.cast_le.mpr
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard (fun j hj => ((A.mem_active).mp hj).le)
      (finite_spectrum A.hd A.good E)
  · rw [riesz, ite_eq_right hγ.ne', rieszMean, ite_eq_right hne,
      tsum_eq_sum (s := A.active E)]
    · exact le_of_eq (Finset.sum_congr rfl fun j hj => by
        rw [max_eq_left (sub_nonneg.mpr ((A.mem_active).mp hj).le)]
        rfl)
    · intro j hj
      rw [max_eq_right (sub_nonpos.mpr (le_of_not_gt (mt A.mem_active.mpr hj))),
        Real.zero_rpow hγ.ne']

/-- The first-moment estimate retains the resolvent loss. -/
theorem residual_main {p : ℕ} (hp : 2 ≤ p) {k : ℝ} (hk : 0 < k) :
    (∑ j ∈ A.active (k^2), (A.leftOver (k^2) j)^((p : ℝ)/2)) ≤
    weylConst ((p : ℝ)/2) A.dim * k ^ (p + A.dim) *
      (A.size - A.loss (((p : ℝ)+A.dim)/(12*k^2))) := by
  have hγ : 1 ≤ (p : ℝ)/2 := by exact (le_div_iff₀ (by norm_num)).2 (by norm_num; exact_mod_cast hp)
  have hγ' : 0 < (p : ℝ)/2 := by linarith
  refine (A.sum_leftOver hγ'.le).trans ?_
  have hh := (A.means hk hγ zero_lt_one).1
  have he : (A.dim : ℝ) + 2 * ((p:ℝ)/2) = ↑(p + A.dim) := by push_cast; ring
  have hc := weylConst_pos hγ'.le A.dim
  rw [meanDeficit, he, Real.rpow_natCast] at hh
  rw [timeScale, he, Nat.cast_add] at hh
  rw [riesz, ite_eq_right hγ'.ne', mul_comm]
  exact (div_le_iff₀ (mul_pos hc (pow_pos hk _))).mp (by linarith)

theorem weyl_compose (p q : ℕ) :
    weylConst 0 p * weylConst ((p : ℝ)/2) q = weylConst 0 (p+q) := by
  have hg := Real.Gamma_pos_of_pos (show 0 < 1 + (p:ℝ)/2 by positivity)
  have hb : (0:ℝ) < 4 * Real.pi := by positivity
  unfold weylConst
  rw [Nat.cast_add, add_div, Real.rpow_add hb, add_zero, Real.Gamma_one, ← add_assoc]
  field_simp

theorem weyl_second {p : ℕ} (hp : 2 ≤ p) (q : ℕ) :
    weylConst 0 p * weylConst ((p : ℝ)/2 - 1) q =
      ((p : ℝ)+q)/p * weylConst 0 (p+q) := by
  rw [← weyl_compose, mul_left_comm]
  congr 1
  have hh : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hg := Real.Gamma_pos_of_pos (show 0 < (p:ℝ)/2 + q/2 by positivity)
  unfold weylConst
  rw [show 1 + ((p : ℝ)/2 - 1) = (p:ℝ)/2 by ring,
    show 1 + (p:ℝ)/2 + (q:ℝ)/2 = ((p:ℝ)/2 + q/2) + 1 by ring,
    add_comm 1 ((p:ℝ)/2), Real.Gamma_add_one (by positivity : (p:ℝ)/2 + q/2 ≠ 0),
    Real.Gamma_add_one (by positivity : (p:ℝ)/2 ≠ 0)]
  field_simp

/-- Exact separation at a closed cutoff. It suffices to sum over strict modes
of the second factor since the first factor's eigenvalues are positive. -/
def Separated (U A B : Domain) : Prop :=
  U.Splits A B ∧ U.size = A.size * B.size ∧
  ∀ E : ℝ, 0 < E → (dirichletCount U.carrier E : ℝ) =
    ∑ j ∈ B.active E, (dirichletCount A.carrier (B.leftOver E j) : ℝ)

end Domain
end Stacks
