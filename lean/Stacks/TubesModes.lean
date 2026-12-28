-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.Means
public import Drum.Proofs.Scale
public import Stacks.Separation
public import Stacks.TubesInterval

@[expose] public section

noncomputable section
namespace Stacks.Tubes

open Drum MeasureTheory Set Stretch
open scoped ContDiff ENNReal RealInnerProductSpace

variable {d m : ℕ}

theorem shrink_eq (a : Euc m) {r : ℝ} (hr : 0 < r) (U : Set (Euc m)) :
    shrink a r U = translateSet (dilateSet r U) (a - r • a) := by
  ext y
  change (∃ x ∈ U, a + r • (x - a) = y) ↔ r⁻¹ • (y - (a - r • a)) ∈ U
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [show a + r • (x - a) - (a - r • a) = r • x by rw [smul_sub]; abel,
      inv_smul_smul₀ hr.ne']
    exact hx
  · intro hy
    refine ⟨_, hy, ?_⟩
    rw [smul_sub, smul_inv_smul₀ hr.ne']
    abel

theorem shrink_good {U : Set (Euc m)} (hu : IsBoundedPosOpen U) (a : Euc m)
    {r : ℝ} (hr : 0 < r) : IsBoundedPosOpen (shrink a r U) := by
  have ho : IsOpen (shrink a r U) := by
    rw [shrink_eq a hr]
    exact hu.1.preimage (show Continuous (fun y => r⁻¹ • (y - (a - r • a))) by fun_prop)
  have hb := hu.2.1.isCompact_closure.image
    (show Continuous (fun x => a + r • (x - a)) by fun_prop)
  exact ⟨ho, hb.isBounded.subset (image_mono subset_closure),
    ho.measure_pos volume ((nonempty_of_measure_ne_zero hu.2.2.ne').image _)⟩

theorem shrink_eig (a : Euc m) {r : ℝ} (hr : 0 < r) (U : Set (Euc m)) (i : ℕ) :
    dirichletEig0 (shrink a r U) i = dirichletEig0 U i / r ^ 2 := by
  rw [shrink_eq a hr, dirichletEig0_translateSet, dirichletEig0_dilateSet hr,
    show (-2:ℤ) = -((2:ℕ):ℤ) by decide, zpow_neg, zpow_natCast, div_eq_mul_inv, mul_comm]

theorem count_mono (hd : 1 ≤ d) {U V : Set (Euc d)}
    (hu : IsBoundedPosOpen U) (hv : IsBoundedPosOpen V) (hi : U ⊆ V) (k : ℝ) :
    count U k ≤ count V k := by
  have hn := nonempty_of_measure_ne_zero hu.2.2.ne'
  have hn' := nonempty_of_measure_ne_zero hv.2.2.ne'
  unfold count
  apply Nat.cast_le.mpr
  rw [dirichletCount, dirichletCount, ite_eq_right hn.ne_empty, ite_eq_right hn'.ne_empty]
  exact Set.ncard_le_ncard (fun i h => (dirichletEig0_anti_domain hd hu.1 hn hi i).trans h)
    (finite_spectrum hd hv.isFiniteVolOpen _)

/-- A finite subcollection may also contain inactive transverse modes.
At a transverse threshold the leftover square root and floor are both zero. -/
theorem finite_modes (D I B : Stacks.Domain) (hs : D.Separated I B) {E : ℝ} (he : 0 < E)
    (C : ℝ) (hi : ∀ t : ℝ, 0 < t → ⌊C * √t⌋₊ ≤ dirichletCount I.carrier t)
    (S : Finset ℕ) :
    (∑ i ∈ S, (⌊C * √(B.leftOver E i)⌋₊ : ℝ)) ≤ dirichletCount D.carrier E := by
  let f := fun i => (⌊C * √(B.leftOver E i)⌋₊ : ℝ)
  rw [hs.2.2 E he]
  calc
    _ = ∑ i ∈ S ∩ B.active E, f i := by
      symm
      refine Finset.sum_subset Finset.inter_subset_left ?_
      intro i his hi'
      have hn : i ∉ B.active E := fun h => hi' (Finset.mem_inter.mpr ⟨his,h⟩)
      have hn' : B.leftOver E i ≤ 0 := sub_nonpos.mpr (le_of_not_gt fun h =>
        hn (B.mem_active.mpr h))
      simp [f, Real.sqrt_eq_zero_of_nonpos hn']
    _ ≤ ∑ i ∈ B.active E, f i := Finset.sum_le_sum_of_subset_of_nonneg
      Finset.inter_subset_right (fun i _ _ => Nat.cast_nonneg _)
    _ ≤ _ := Finset.sum_le_sum fun i h => Nat.cast_le.mpr (hi _ (B.leftOver_bounds h).1)

theorem cylinder_modes (hd : 2 ≤ d) {U : Set (Euc (d-1))} (hu : IsBoundedPosOpen U)
    {w : ℝ} (hw : 0 < w)
    {k : ℝ} (hk : 0 < k) (S : Finset ℕ) :
    (∑ i ∈ S, (⌊2*w*c 1 * √(k^2 - dirichletEig0 U i)⌋₊ : ℝ)) ≤
      count (tube (join hd) U w) k := by
  have hs := Separation.separated (tube_splits hd hu hw)
  have h := finite_modes _ _ _ hs (sq_pos_of_pos hk) (2*w*c 1) (interval_lower w hw) S
  simp only [Stacks.Domain.leftOver, drum] at h
  exact h

/-- Stretch the actual inner cylinder, separate its variables, and use
domain monotonicity into the stretched ambient domain. -/
theorem modes (hd : 2 ≤ d)
    {U : Set (Euc (d-1))} (hu : IsBoundedPosOpen U) (a : Euc (d-1))
    {r : ℝ} (hr : 0 < r) {V : Set (Euc d)} (hv : Smooth V)
    (hi : tube (join hd) (shrink a r U) r ⊆ V)
    {L : ℝ} (hL : 1 ≤ L) {k : ℝ} (hk : 0 < k) (S : Finset ℕ) :
    (∑ i ∈ S, (⌊L * (2*r*c 1 * √(k^2 - dirichletEig0 U i / r^2))⌋₊ : ℝ)) ≤
      count (stretch (pole hd) L '' V) k := by
  have hw := mul_pos (zero_lt_one.trans_le hL) hr
  have hsub := image_mono (f := stretch (pole hd) L) hi
  rw [stretch_tube hd _ _ hL] at hsub
  have hD := Test.domain (⟨hd, V, hv.1, stretch (pole hd) L, k, hk⟩ : Test d)
  have hB := shrink_good hu a hr
  apply le_trans _ (count_mono (by omega) (tube_good hd hB hw) hD hsub k)
  apply le_trans _ (cylinder_modes hd hB hw hk S)
  apply le_of_eq
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [shrink_eig a hr, show 2*(L*r)*c 1 = L*(2*r*c 1) by ring, mul_assoc L]

end Stacks.Tubes
end
