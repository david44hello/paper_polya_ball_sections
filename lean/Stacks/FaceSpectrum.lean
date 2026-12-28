-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Stacks.Tubes
public import Stacks.Crude
public import Stacks.FaceLimit

@[expose] public noncomputable section
open Drum MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff
namespace Stacks.Face
open Stretch

variable {m d : ℕ} {U K D : Set (Euc m)} {W : ℕ → Set (Euc m)} {k : ℝ}


/-- If the face has empty interior, every section near the face has small
volume. The universal closed count bound makes all these sections inactive
at a fixed frequency. -/
theorem inactive (hm : 1 ≤ m) (hk : 0 < k)
    (hK : IsCompact K) (hc : Convex ℝ K) (hne : interior K = ∅)
    (hw : ∀ j, IsBoundedPosOpen (W j)) (hs : Closes W K) :
    ∀ᶠ j in atTop, ∀ i, k^2 ≤ dirichletEig0 (W j) i := by
  have hzero : volume K = 0 := by
    have he := hc.addHaar_frontier volume
    rwa [frontier,hK.isClosed.closure_eq,hne,sdiff_empty] at he
  let c := weylConst 0 m * Real.exp 1 * (k^2)^((m:ℝ)/2)
  have hc' : 0 < c := by have := weylConst_pos (le_refl (0:ℝ)) m; unfold c; positivity
  obtain ⟨O,hi,ho,hv⟩ := K.exists_isOpen_lt_of_lt (ENNReal.ofReal c⁻¹)
    (by rw [hzero]; exact ENNReal.ofReal_pos.mpr (by positivity))
  filter_upwards [hs O ho hi] with j hj i
  have bound : vol (W j) < c⁻¹ := by
    have hx := (measure_mono hj).trans_lt hv
    have he := (ENNReal.toReal_lt_toReal (hw j).2.1.measure_lt_top.ne
      ENNReal.ofReal_ne_top).mpr hx
    rwa [ENNReal.toReal_ofReal (inv_pos.mpr hc').le] at he
  by_contra! hh
  have hn := dirichletEig0_mono hm (hw j).1
    (nonempty_of_measure_ne_zero (hw j).2.2.ne') (Nat.zero_le i)
  have h1 : 1 ≤ dirichletCount (W j) (k^2) :=
    (le_dirichletCount_iff_eig_le hm (hw j).isFiniteVolOpen le_rfl).mpr (by
      simpa [dirichletEig] using hn.trans hh.le)
  have hcount := Crude.count_bound (Tubes.drum hm (hw j)) (sq_pos_of_pos hk)
  have hlt : (dirichletCount (W j) (k^2) : ℝ) < 1 := by
    refine lt_of_le_of_lt hcount ?_
    change weylConst 0 m * (Real.exp 1 * vol (W j)) * (k^2)^((m:ℝ)/2) < 1
    have hh' := (mul_lt_mul_of_pos_left bound hc').trans_eq (mul_inv_cancel₀ hc'.ne')
    unfold c at hh'
    linarith only [hh']
  exact hlt.not_ge (by exact_mod_cast h1)

theorem common_cutoff (hm : 1 ≤ m) (hd : IsBoundedPosOpen D)
    (hw : ∀ j, IsBoundedPosOpen (W j)) (hu : IsBoundedPosOpen U)
    (hi : ∀ j, U ⊆ W j) (hD : ∀ j, W j ⊆ D) (k : ℝ) :
    ∃ S : Finset ℕ, ∀ i ∉ S, k^2 ≤ dirichletEig0 U i ∧
      ∀ j, k^2 ≤ dirichletEig0 (W j) i := by
  let S := finite_spectrum hm hd.isFiniteVolOpen (k^2)
  refine ⟨S.toFinset,fun i hn => ?_⟩
  have h : k^2 ≤ dirichletEig0 D i :=
    le_of_not_gt fun ht => hn (Set.Finite.mem_toFinset S |>.mpr ht.le)
  exact ⟨h.trans (monotone_eig hm hu ((hi 0).trans (hD 0)) i),
    fun j => h.trans (monotone_eig hm (hw j) (hD j) i)⟩

theorem face_limit (hm : 1 ≤ m) (hK : IsCompact K) (hc : Convex ℝ K)
    (hne : (interior K).Nonempty) (hw : ∀ j, IsBoundedPosOpen (W j))
    (hi : ∀ j, K ⊆ W j) (hs : Closes W K) (hd : IsBoundedPosOpen D)
    (hD : ∀ j, W j ⊆ D) (k : ℝ) : FaceLimit W (interior K) k := by
  have hu : IsBoundedPosOpen (interior K) :=
    ⟨isOpen_interior,hK.isBounded.subset interior_subset,isOpen_interior.measure_pos volume hne⟩
  have ho (j) := interior_subset.trans (hi j)
  refine ⟨hu,hc.interior,volume_limit hc hu hw hi hs,
    spectrum_limit hm hc hu hw hi hs,common_cutoff hm hd hw hu ho hD k,
    fun i => dirichletEig0_mono hm hu.1 hne (Nat.zero_le i),?_⟩
  refine Eventually.of_forall fun j => ⟨?_,monotone_eig hm hu (ho j),?_⟩
  · exact ENNReal.toReal_mono (hw j).2.1.measure_lt_top.ne (measure_mono (ho j))
  · exact strict_eig hm hK hu (hw j).1 (hi j)

end Stacks.Face
