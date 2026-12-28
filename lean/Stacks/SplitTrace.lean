-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Drum.Proofs.AxialAdapt

@[expose] public section
open Drum Axial
open scoped RealInnerProductSpace
noncomputable section
namespace Stacks.SplitTrace

variable {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- A contraction on synthesis also satisfies Bessel's inequality. -/
theorem short_bessel {n : ℕ} {f : Fin n → G} (hf : Short f) (x : G) :
    ∑ i, ⟪f i, x⟫ ^ 2 ≤ ‖x‖ ^ 2 := by
  let a := fun i => ⟪f i, x⟫
  have h := sq_nonneg ‖(∑ i, a i • f i) - x‖
  rw [norm_sub_sq_real, sum_inner] at h
  simp only [real_inner_smul_left, a, ← sq] at h
  linarith [hf a]

/-- Compare a short list in a finite subspace with a full orthonormal basis.
Only the restriction to the subspace and its finite image need an adjoint. -/
theorem short_sum_le_basis (A : G →ₗ[ℝ] H) (X : Submodule ℝ G) [FiniteDimensional ℝ X]
    {m n : ℕ} (e : OrthonormalBasis (Fin m) ℝ X) {f : Fin n → G}
    (hf : Short f) (hx : ∀ i, f i ∈ X) :
    ∑ i, ‖A (f i)‖ ^ 2 ≤ ∑ j, ‖A (e j)‖ ^ 2 := by
  let T := (A.domRestrict X).rangeRestrict
  let d := stdOrthonormalBasis ℝ (A.domRestrict X).range
  let u : Fin n → X := fun i => ⟨f i, hx i⟩
  change ∑ i, ‖T (u i)‖ ^ 2 ≤ ∑ j, ‖T (e j)‖ ^ 2
  simp_rw [← d.sum_sq_inner_left]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun k _ => ?_
  simp_rw [← T.adjoint_inner_right]
  rw [e.sum_sq_inner_right]
  exact short_bessel hf (T.adjoint (d k) : G)

/-- The two lists can be chosen independently. On a common input basis the
two squared norms add up exactly, so the original bound is spent only once. -/
theorem split_sum_le (B : G →ₗ[ℝ] H) {c : ℝ} (hb : SquareBound B c)
    (Q : H →ₗ[ℝ] H) (hq : ∀ z, ‖Q z‖ ^ 2 + ‖z - Q z‖ ^ 2 = ‖z‖ ^ 2)
    {m n : ℕ} {u : Fin m → G} {f : Fin n → G} (hu : Short u) (hf : Short f) :
    (∑ i, ‖Q (B (u i))‖ ^ 2) + (∑ i, ‖B (f i) - Q (B (f i))‖ ^ 2) ≤ c := by
  let X := Submodule.span ℝ (Set.range u ∪ Set.range f)
  have hfin : Module.Finite ℝ X :=
    Module.Finite.span_of_finite ℝ ((Set.finite_range u).union (Set.finite_range f))
  let e := stdOrthonormalBasis ℝ X
  have huX (i) : u i ∈ X := Submodule.subset_span (Or.inl (Set.mem_range_self i))
  have hfX (i) : f i ∈ X := Submodule.subset_span (Or.inr (Set.mem_range_self i))
  calc
    _ ≤ (∑ j, ‖Q (B (e j))‖ ^ 2) + (∑ j, ‖B (e j) - Q (B (e j))‖ ^ 2) :=
      add_le_add (short_sum_le_basis (Q.comp B) X e hu huX)
        (short_sum_le_basis (B - Q.comp B) X e hf hfX)
    _ = ∑ j, ‖B (e j)‖ ^ 2 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => hq (B (e j))
    _ ≤ c := hb _ (X.subtypeₗᵢ ∘ e) (e.orthonormal.comp_linearIsometry _)

/-- Reserve the supremum of the first output's orthonormal sums. The
remaining trace bounds the complementary output on every short list. -/
theorem split_trace (B : G →ₗ[ℝ] H) {c : ℝ} (hb : SquareBound B c)
    (Q : H →ₗ[ℝ] H) (hq : ∀ z, ‖Q z‖ ^ 2 + ‖z - Q z‖ ^ 2 = ‖z‖ ^ 2) :
    ∃ a b : ℝ, a + b ≤ c ∧ SquareBound (Q.comp B) a ∧
      ∀ (n : ℕ) (f : Fin n → G), Short f → ∑ i, ‖B (f i) - Q (B (f i))‖ ^ 2 ≤ b := by
  let S := {s : ℝ | ∃ (m : ℕ) (u : Fin m → G), Orthonormal ℝ u ∧
    (∑ i, ‖Q (B (u i))‖ ^ 2) = s}
  have hne : S.Nonempty := by
    refine ⟨0, 0, Fin.elim0, ?_, by simp⟩
    rw [orthonormal_iff_ite]
    exact fun i => Fin.elim0 i
  have hub (n : ℕ) (f : Fin n → G) (hf : Short f) :
      c - (∑ i, ‖B (f i) - Q (B (f i))‖ ^ 2) ∈ upperBounds S := by
    rintro _ ⟨m, u, hu, rfl⟩
    have hs : Short u := by
      intro a
      rw [← real_inner_self_eq_norm_sq, hu.inner_sum]
      simp [sq]
    exact le_sub_iff_add_le.mpr (split_sum_le B hb Q hq hs hf)
  have hbd : BddAbove S := ⟨_, hub 0 Fin.elim0 (by intro a; simp)⟩
  refine ⟨sSup S, c - sSup S, by rw [add_sub_cancel], ?_, ?_⟩
  · intro m u hu
    exact le_csSup hbd ⟨m, u, hu, rfl⟩
  · intro n f hf
    exact le_sub_comm.mpr (csSup_le hne (hub n f hf))

end Stacks.SplitTrace
end
