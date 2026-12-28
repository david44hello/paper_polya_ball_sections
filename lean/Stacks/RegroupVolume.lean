-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.Domains

@[expose] public section

open Drum MeasureTheory Set
open scoped ENNReal

noncomputable section
namespace Stacks.Regroup

variable {d a b : ℕ} {U A B : Domain} {ι : Type} [Fintype ι]

/-- Read the Euclidean coordinates in any prescribed order, as a tuple of real numbers. -/
theorem volume_preserving_coords (e : Fin d ≃ ι) :
    MeasurePreserving (fun (z : Euc d) (i : ι) => z (e.symm i)) :=
  (volume_preserving_arrowCongr' e (MeasurableEquiv.refl ℝ)
    (MeasurePreserving.id volume)).comp (PiLp.volume_preserving_ofLp (Fin d))

/-- The two blocks in a splitting carry the ordinary product of their Euclidean volumes. -/
theorem volume_preserving_split (e : Fin d ≃ Fin a ⊕ Fin b) :
    MeasurePreserving (fun z : Euc d =>
      ((WithLp.toLp 2 fun i => z (e.symm (.inl i)),
        WithLp.toLp 2 fun j => z (e.symm (.inr j))) : Euc a × Euc b)) := by
  have h := volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin a ⊕ Fin b => ℝ)
  exact ((PiLp.volume_preserving_toLp (Fin a)).prod
    (PiLp.volume_preserving_toLp (Fin b))).comp (h.comp (volume_preserving_coords e))

theorem splits_volume (h : U.Splits A B) :
    volume U.carrier = volume A.carrier * volume B.carrier := by
  obtain ⟨_, e, he⟩ := h
  have hpre := (volume_preserving_split e).measure_preimage
    (A.good.1.measurableSet.prod B.good.1.measurableSet).nullMeasurableSet
  rw [Measure.volume_eq_prod (Euc A.dim) (Euc B.dim), Measure.prod_prod] at hpre
  refine Eq.trans ?_ hpre
  exact congrArg volume (Set.ext he)

theorem splits_size (h : U.Splits A B) : U.size = A.size * B.size := by
  unfold Domain.size vol
  rw [splits_volume h, ENNReal.toReal_mul]

theorem splits_symm (h : U.Splits A B) : U.Splits B A := by
  obtain ⟨hd, e, he⟩ := h
  exact ⟨hd.trans (Nat.add_comm _ _), e.trans (Equiv.sumComm _ _),
    fun z => (he z).trans and_comm⟩

/-- Currying a flat tuple into a family of tuples preserves volume. Check the inverse
on rectangles in the flat space, where the identity reduces to a finite double product. -/
theorem volume_preserving_curry (n : ι → ℕ) :
    MeasurePreserving (MeasurableEquiv.piCurry (fun i (_ : Fin (n i)) => ℝ)) := by
  let c := MeasurableEquiv.piCurry (fun i (_ : Fin (n i)) => ℝ)
  suffices h : MeasurePreserving c.symm from h.symm c.symm
  refine ⟨c.symm.measurable, ?_⟩
  rw [volume_pi (α := fun _ : (Σ i, Fin (n i)) => ℝ)]
  refine (Measure.pi_eq fun s _ => ?_).symm
  have hpre : c.symm ⁻¹' univ.pi s =
      univ.pi (fun i => univ.pi (fun j => s ⟨i, j⟩)) := by
    ext x
    simp only [mem_preimage, mem_univ_pi, Sigma.forall]
    rfl
  rw [MeasurableEquiv.map_apply, hpre, volume_pi_pi, Fintype.prod_sigma]
  exact Finset.prod_congr rfl fun i _ => volume_pi_pi _

/-- Coordinate projection to all the factors of an arbitrarily permuted product. -/
def blocks (V : ι → Domain) (e : Fin d ≃ (Σ i, Fin (V i).dim))
    (z : Euc d) (i : ι) : Euc (V i).dim :=
  WithLp.toLp 2 fun j => z (e.symm ⟨i, j⟩)

variable {V : ι → Domain}

omit [Fintype ι] in
theorem continuous_blocks (e : Fin d ≃ (Σ i, Fin (V i).dim)) :
    Continuous (blocks V e) := by
  exact continuous_pi fun i => (PiLp.continuous_toLp 2 (fun _ : Fin (V i).dim => ℝ)).comp
    (continuous_pi fun j => PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) (e.symm ⟨i, j⟩))

theorem volume_preserving_blocks (e : Fin d ≃ (Σ i, Fin (V i).dim)) :
    MeasurePreserving (blocks V e) := by
  have h := volume_preserving_pi (fun i => PiLp.volume_preserving_toLp (Fin (V i).dim))
  exact h.comp ((volume_preserving_curry (fun i => (V i).dim)).comp
    (volume_preserving_coords e))

theorem blocks_volume (e : Fin d ≃ (Σ i, Fin (V i).dim)) :
    volume (blocks V e ⁻¹' univ.pi fun i => (V i).carrier) = ∏ i, volume (V i).carrier := by
  rw [(volume_preserving_blocks e).measure_preimage
      (MeasurableSet.univ_pi fun i => (V i).good.1.measurableSet).nullMeasurableSet,
    volume_pi_pi]

theorem product_volume (h : U.Product V) : volume U.carrier = ∏ i, volume (V i).carrier := by
  obtain ⟨_, e, he⟩ := h
  have hU : U.carrier = blocks V e ⁻¹' univ.pi fun i => (V i).carrier :=
    Set.ext fun z => (he z).trans mem_univ_pi.symm
  rw [hU, blocks_volume]

theorem product_size (h : U.Product V) : U.size = ∏ i, (V i).size := by
  unfold Domain.size vol
  rw [product_volume h, ENNReal.toReal_prod]

/-- Any nonempty finite family of admissible factors gives an admissible product.
Its carrier is the inverse image of the product of the original open sets. -/
theorem exists_product [Nonempty ι] (V : ι → Domain) : ∃ U : Domain, U.Product V := by
  let d := ∑ i, (V i).dim
  have hd : 0 < d := Finset.sum_pos (fun i _ => (V i).hd) Finset.univ_nonempty
  have hc : Fintype.card (Σ i, Fin (V i).dim) = d := by
    simp [Fintype.card_sigma, d]
  let e := (Fintype.equivFinOfCardEq hc).symm
  let S := blocks V e ⁻¹' univ.pi fun i => (V i).carrier
  have hopen : IsOpen S :=
    (isOpen_set_pi (finite_univ) fun i _ => (V i).good.1).preimage (continuous_blocks e)
  have hvol : 0 < (volume S).toReal := by
    rw [show volume S = _ from blocks_volume e, ENNReal.toReal_prod]
    exact Finset.prod_pos fun i _ => (V i).size_pos
  exact ⟨⟨d, hd, S, hopen, ENNReal.toReal_pos_iff.mp hvol⟩, rfl, e,
    fun _ => mem_univ_pi⟩

end Stacks.Regroup
end
