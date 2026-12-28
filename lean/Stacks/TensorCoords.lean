-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.RegroupVolume
public import Stacks.TensorForm

@[expose] public section

open Drum MeasureTheory Set
open scoped ContDiff ENNReal

noncomputable section
namespace Stacks.Tensor

/-- A choice of the permutation witnessing a splitting. -/
structure Split (U A B : Domain) where
  perm : Fin U.dim ≃ Fin A.dim ⊕ Fin B.dim
  mem : ∀ z : Euc U.dim, z ∈ U.carrier ↔
    (WithLp.toLp 2 fun i => z (perm.symm (.inl i))) ∈ A.carrier ∧
    (WithLp.toLp 2 fun j => z (perm.symm (.inr j))) ∈ B.carrier

variable {U A B : Domain}

theorem split_nonempty (h : U.Splits A B) : Nonempty (Split U A B) := by
  obtain ⟨_, e, he⟩ := h
  exact ⟨e, he⟩

namespace Split
variable (c : Split U A B)

include c in
theorem splits : U.Splits A B := by
  refine ⟨?_, c.perm, c.mem⟩
  simpa only [Fintype.card_fin, Fintype.card_sum] using Fintype.card_congr c.perm

def flip : Split U B A :=
  ⟨c.perm.trans (Equiv.sumComm _ _), fun z => (c.mem z).trans and_comm⟩

set_option synthInstance.maxHeartbeats 80000 in
/-- Coordinate decomposition as a continuous linear equivalence. -/
def coords : Euc U.dim ≃L[ℝ] Euc A.dim × Euc B.dim :=
  LinearEquiv.toContinuousLinearEquiv
    ({
      toFun := fun z => (WithLp.toLp 2 fun i => z (c.perm.symm (.inl i)),
                         WithLp.toLp 2 fun j => z (c.perm.symm (.inr j)))
      invFun := fun p => WithLp.toLp 2 fun k =>
        Sum.elim (fun i => p.1 i) (fun j => p.2 j) (c.perm k)
      left_inv := by
        intro z
        ext k
        obtain ⟨u, rfl⟩ := c.perm.symm.surjective k
        cases u <;> simp
      right_inv := by
        intro p
        ext k <;> simp
      map_add' := by intros; rfl
      map_smul' := by intros; rfl } : Euc U.dim ≃ₗ[ℝ] Euc A.dim × Euc B.dim)

theorem mem_iff (z : Euc U.dim) :
    z ∈ U.carrier ↔ c.coords z ∈ A.carrier ×ˢ B.carrier :=
  c.mem z

theorem flip_coords (z : Euc U.dim) : c.flip.coords z = (c.coords z).swap := rfl

theorem flip_symm (p : Euc B.dim × Euc A.dim) :
    c.flip.coords.symm p = c.coords.symm p.swap := by
  apply c.flip.coords.injective
  rw [ContinuousLinearEquiv.apply_symm_apply, flip_coords, ContinuousLinearEquiv.apply_symm_apply,
    Prod.swap_swap]

def left (i : Fin A.dim) : Fin U.dim := c.perm.symm (.inl i)

theorem coords_single (i : Fin A.dim) :
    c.coords (EuclideanSpace.single (c.left i) (1 : ℝ)) = (EuclideanSpace.single i (1 : ℝ), 0) := by
  change (WithLp.toLp 2 (fun k => (EuclideanSpace.single (c.left i) (1 : ℝ))
    (c.perm.symm (.inl k))), WithLp.toLp 2 (fun k =>
    (EuclideanSpace.single (c.left i) (1 : ℝ)) (c.perm.symm (.inr k)))) =
      ((EuclideanSpace.single i 1, 0) : Euc A.dim × Euc B.dim)
  ext k <;> simp [EuclideanSpace.single, PiLp.single_apply, left]

theorem kinetic_split (u : Euc U.dim → ℝ) :
    kinetic U u = (∑ i, square U (pd (c.left i) u)) +
      ∑ j, square U (pd (c.flip.left j) u) := by
  let f := fun k => square U (pd k u)
  exact ((Equiv.sum_comp c.perm.symm f).symm.trans
    (Fintype.sum_sum_type fun k => f (c.perm.symm k)))

/-- The normalized law of the two coordinate blocks is the product law. -/
theorem integral_coords (g : Euc A.dim × Euc B.dim → ℝ) :
    (∫ z, g (c.coords z) ∂prob U) = ∫ p, g p ∂(prob A).prod (prob B) := by
  have hv : MeasurePreserving c.coords := Regroup.volume_preserving_split c.perm
  have he : MeasurableEmbedding c.coords := c.coords.toHomeomorph.measurableEmbedding
  have hpre : U.carrier = c.coords ⁻¹' (A.carrier ×ˢ B.carrier) := Set.ext c.mem_iff
  rw [integral_prob, hpre, hv.setIntegral_preimage_emb he,
    Measure.volume_eq_prod (Euc A.dim) (Euc B.dim), ← Measure.prod_restrict,
    Regroup.splits_size c.splits]
  unfold prob Domain.size vol
  rw [Measure.prod_smul_left, Measure.prod_smul_right,
    integral_smul_measure, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_inv,
    smul_eq_mul, smul_eq_mul, div_eq_inv_mul, mul_inv, mul_assoc]

theorem integral_symm (u : Euc U.dim → ℝ) :
    (∫ p, u (c.coords.symm p) ∂(prob A).prod (prob B)) = ∫ z, u z ∂prob U := by
  rw [← c.integral_coords (fun p => u (c.coords.symm p))]
  simp only [ContinuousLinearEquiv.symm_apply_apply]

end Split

end Stacks.Tensor
end
