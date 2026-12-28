-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.RegroupVolume
public import Drum.Proofs.UpperTrialReal

@[expose] public section

open Drum Drum.Projection Drum.UpperTrial MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

noncomputable section
namespace Stacks.Separation

/-- Both orientations of the coordinate map will be used in the slicing argument. -/
structure Chart (U A B : Domain) where
  split : Euc U.dim ≃L[ℝ] Euc A.dim × Euc B.dim
  vol : MeasurePreserving split
  mem : ∀ z, z ∈ U.carrier ↔ (split z).1 ∈ A.carrier ∧ (split z).2 ∈ B.carrier
  order : Fin U.dim ≃ Fin A.dim ⊕ Fin B.dim
  left : ∀ i, split (EuclideanSpace.single (order.symm (.inl i)) 1) =
    (EuclideanSpace.single i 1, 0)
  right : ∀ i, split (EuclideanSpace.single (order.symm (.inr i)) 1) =
    (0, EuclideanSpace.single i 1)

variable {U A B : Domain}

set_option synthInstance.maxHeartbeats 80000 in
set_option maxHeartbeats 600000 in
theorem chart_of_splits (h : U.Splits A B) : Nonempty (Chart U A B) := by
  obtain ⟨_, e, he⟩ := h
  let L : Euc U.dim ≃ₗ[ℝ] Euc A.dim × Euc B.dim :=
    { toFun := fun z => (WithLp.toLp 2 fun i => z (e.symm (.inl i)),
        WithLp.toLp 2 fun j => z (e.symm (.inr j)))
      invFun := fun p => WithLp.toLp 2 fun i => Sum.elim p.1 p.2 (e i)
      left_inv := by
        intro z
        ext i
        obtain ⟨s, rfl⟩ := e.symm.surjective i
        cases s <;> simp
      right_inv := by intro p; ext i <;> simp
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hL (z : Euc U.dim) : L z = (WithLp.toLp 2 fun i => z (e.symm (.inl i)),
      WithLp.toLp 2 fun j => z (e.symm (.inr j))) := rfl
  refine ⟨L.toContinuousLinearEquiv, Regroup.volume_preserving_split e, he, e, ?_, ?_⟩
  · intro i
    change L _ = _
    ext j <;> simp [hL, EuclideanSpace.single, PiLp.single_apply]
  · intro i
    change L _ = _
    ext j <;> simp [hL, EuclideanSpace.single, PiLp.single_apply]

namespace Chart

variable (c : Chart U A B)

def flip : Chart U B A where
  split := c.split.trans (ContinuousLinearEquiv.prodComm ℝ _ _)
  vol := Measure.measurePreserving_swap.comp c.vol
  mem z := (c.mem z).trans and_comm
  order := c.order.trans (Equiv.sumComm _ _)
  left i := congrArg Prod.swap (c.right i)
  right i := congrArg Prod.swap (c.left i)

theorem unsplit : MeasurePreserving c.split.symm :=
  c.vol.symm c.split.toHomeomorph.toMeasurableEquiv

def slice (w : Euc U.dim → ℝ) (x : Euc A.dim) (y : Euc B.dim) : ℝ :=
  w (c.split.symm (x,y))

def tensor (f : Euc A.dim → ℝ) (g : Euc B.dim → ℝ) (z : Euc U.dim) : ℝ :=
  f (c.split z).1 * g (c.split z).2

theorem tensor_flip (f : Euc A.dim → ℝ) (g : Euc B.dim → ℝ) :
    c.flip.tensor g f = c.tensor f g := by
  funext z
  exact mul_comm _ _

theorem tensor_test (f : testFunctions A.carrier) (g : testFunctions B.carrier) :
    c.tensor f.val g.val ∈ testFunctions U.carrier := by
  have h : tsupport (c.tensor f.val g.val) ⊆
      c.split.symm '' (tsupport f.val ×ˢ tsupport g.val) := by
    apply closure_minimal _ (((f.property.2.1.prod g.property.2.1).image
      c.split.symm.continuous).isClosed)
    intro z hz
    have hn := mul_ne_zero_iff.mp (Function.mem_support.mp hz :
      f.val (c.split z).1 * g.val (c.split z).2 ≠ 0)
    exact ⟨c.split z, ⟨subset_tsupport _ hn.1, subset_tsupport _ hn.2⟩,
      c.split.symm_apply_apply z⟩
  refine ⟨(f.property.1.comp (contDiff_fst.comp c.split.contDiff)).mul
    (g.property.1.comp (contDiff_snd.comp c.split.contDiff)), ?_, h.trans ?_⟩
  · exact ((f.property.2.1.prod g.property.2.1).image c.split.symm.continuous).of_isClosed_subset
      (isClosed_tsupport _) h
  · rintro z ⟨p, hp, rfl⟩
    rw [c.mem, c.split.apply_symm_apply]
    exact ⟨f.property.2.2 hp.1, g.property.2.2 hp.2⟩

variable (w : testFunctions U.carrier)

def shadow := (fun z => (c.split z).2) '' tsupport w.val

theorem shadow_compact : IsCompact (c.shadow w) :=
  w.property.2.1.image c.split.continuous.snd

theorem shadow_subset : c.shadow w ⊆ B.carrier := by
  rintro _ ⟨z, hz, rfl⟩
  exact ((c.mem z).mp (w.property.2.2 hz)).2

theorem slice_zero (x : Euc A.dim) {y : Euc B.dim} (hy : y ∉ c.shadow w) :
    c.slice w.val x y = 0 := by
  by_contra hn
  exact hy ⟨c.split.symm (x,y), subset_tsupport _ hn, by simp⟩

theorem slice_test (x : Euc A.dim) :
    c.slice w.val x ∈ testFunctions B.carrier := by
  have h : tsupport (c.slice w.val x) ⊆ c.shadow w := by
    exact closure_minimal (fun y hy => by
      by_contra hn
      exact hy (c.slice_zero w x hn)) (c.shadow_compact w).isClosed
  exact ⟨w.property.1.comp (c.split.symm.contDiff.comp (contDiff_const.prodMk contDiff_id)),
    (c.shadow_compact w).of_isClosed_subset (isClosed_tsupport _) h, h.trans (c.shadow_subset w)⟩

set_option synthInstance.maxHeartbeats 80000 in
theorem pd_slice (x : Euc A.dim) (y : Euc B.dim) (i : Fin B.dim) :
    pd i (c.slice w.val x) y =
      pd (c.order.symm (.inr i)) w.val (c.split.symm (x,y)) := by
  have he : c.split.symm (0, EuclideanSpace.single i 1) =
      EuclideanSpace.single (c.order.symm (.inr i)) 1 := by
    rw [← c.right i, c.split.symm_apply_apply]
  have hxy : HasFDerivAt (fun y : Euc B.dim => (x, y))
      (ContinuousLinearMap.inr ℝ (Euc A.dim) (Euc B.dim)) y :=
    (hasFDerivAt_const x y).prodMk (hasFDerivAt_id _)
  have hd := (w.property.1.differentiable (by simp) (c.split.symm (x,y))).hasFDerivAt.comp y
    (c.split.symm.toContinuousLinearMap.hasFDerivAt.comp y hxy)
  unfold pd
  rw [show fderiv ℝ (c.slice w.val x) y = _ from hd.fderiv]
  change fderiv ℝ w.val _ (c.split.symm (0, EuclideanSpace.single i 1)) = _
  rw [he]

/-- Part of the Dirichlet integrand from the second coordinate block. -/
def part (z : Euc U.dim) : ℝ :=
  ∑ i : Fin B.dim, (pd (c.order.symm (.inr i)) w.val z)^2

theorem part_int : Integrable (c.part w) := by
  unfold part
  refine integrable_finsetSum _ fun i _ => MemLp.integrable_sq ?_
  apply Continuous.memLp_of_hasCompactSupport
  · exact (w.property.1.continuous_fderiv (by simp)).clm_apply continuous_const
  · exact w.property.2.1.fderiv_apply ℝ _

theorem energy_split :
    energy w.val = (∫ z, c.flip.part w z) + ∫ z, c.part w z := by
  rw [← integral_add (c.flip.part_int w) (c.part_int w)]
  unfold energy gradSq
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  dsimp only
  rw [← c.order.symm.sum_comp (fun i => (pd i w.val z)^2), Fintype.sum_sum_type]
  rfl

theorem part_slices :
    Integrable (fun x => energy (c.slice w.val x)) ∧
    (∫ x, energy (c.slice w.val x)) = ∫ z, c.part w z := by
  have h : Integrable (c.part w ∘ c.split.symm) (volume.prod volume) :=
    c.unsplit.integrable_comp_of_integrable (c.part_int w)
  have he : (fun x => energy (c.slice w.val x)) =
      fun x => ∫ y, c.part w (c.split.symm (x,y)) := by
    funext x
    simp only [energy, gradSq, c.pd_slice, part]
  rw [he]
  exact ⟨h.integral_prod_left, (integral_prod _ h).symm.trans
    (c.unsplit.integral_comp c.split.symm.toHomeomorph.measurableEmbedding _)⟩

theorem mass_slices :
    Integrable (fun x => mass (c.slice w.val x)) ∧
    (∫ x, mass (c.slice w.val x)) = mass w.val := by
  have h : Integrable ((fun z => w.val z ^ 2) ∘ c.split.symm) (volume.prod volume) :=
    c.unsplit.integrable_comp_of_integrable
      (w.property.1.continuous.memLp_of_hasCompactSupport w.property.2.1 (p := 2)).integrable_sq
  exact ⟨h.integral_prod_left, (integral_prod _ h).symm.trans
    (c.unsplit.integral_comp c.split.symm.toHomeomorph.measurableEmbedding
      (fun z => w.val z ^ 2))⟩

end Chart

end Stacks.Separation
end
