-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.BoxChange
public import Drum.Analysis
public import Stacks.OuterMotionCompare

@[expose] public noncomputable section

open Set MeasureTheory Filter Topology
open scoped ContDiff RealInnerProductSpace NNReal

namespace Stacks.Boxes
open Stacks.Stretch Drum

open Stacks.Infimum OuterMotion

/-- Outer approximation of a bounded smooth section at fixed frequency.
All modes that can enter the sum for a distortion factor below two
belong to a single finite set for the original section. -/
theorem outer_approx {m p : ℕ} (hm : 0 < m) (hp : 0 < p) {X : Set (Euc m)} (hx : Smooth X)
    (k : ℝ) (hk : 0 < k) (ε : ℝ) (he : 0 < ε) :
    ∃ Y : Set (Euc m), IsBoundedPosOpen Y ∧ closure X ⊆ Y ∧
      sectionSum p Y k ≤ sectionSum p X k + ε := by
  let D : Stacks.Domain := ⟨m,hm,X,hx.1.isFiniteVolOpen⟩
  let s := D.active (k^2 * 2^2)
  let F (j : ℕ) (a : ℝ) := (max (k^2 - dirichletEig0 X j / a^2) 0) ^ ((p : ℝ) / 2)
  have hX : sectionSum p X k = c p * ∑ j ∈ s, modes p X k j := by
    refine sections_eq hp hx.1 fun j hj => D.mem_active.mpr ?_
    exact hj.trans (by nlinarith [sq_pos_of_pos hk])
  have ht : Tendsto (fun a : ℝ => a) (𝓝[>] 1) (𝓝 1) := nhdsWithin_le_nhds
  have hf (j) : Tendsto (F j) (𝓝[>] 1) (𝓝 (modes p X k j)) := by
    have hq : Tendsto (fun a : ℝ => dirichletEig0 X j / a^2) (𝓝[>] 1)
        (𝓝 (dirichletEig0 X j)) := by
      have h := (tendsto_const_nhds (x := dirichletEig0 X j)).div (ht.pow 2) (by norm_num)
      rw [one_pow,div_one] at h
      exact h
    exact ((tendsto_const_nhds.sub hq).max tendsto_const_nhds).rpow_const
      (.inr (by positivity))
  have hs : Tendsto (fun a => c p * ∑ j ∈ s, F j a) (𝓝[>] 1) (𝓝 (sectionSum p X k)) := by
    rw [hX]
    exact (tendsto_finsetSum s (fun j _ => hf j)).const_mul _
  have hsmall : ∀ᶠ a : ℝ in 𝓝[>] 1, a ∈ Ioo (1:ℝ) 2 := Ioo_mem_nhdsGT (by norm_num)
  obtain ⟨a,⟨ha,ha'⟩,hε⟩ := (hsmall.and (hs.eventually_lt_const
    (lt_add_of_pos_right _ he))).exists
  have ha₀ : 0 < a := zero_lt_one.trans ha
  obtain ⟨e,he',hsub,hd⟩ := enlarge hx ha
  let Y := e '' X
  have hy : IsBoundedPosOpen Y := by
    have ho : IsOpen Y := e.isOpenMap X hx.1.1
    exact ⟨ho,(hx.1.2.1.isCompact_closure.image e.continuous).isBounded.subset
      (image_mono subset_closure),ho.measure_pos _ ((nonempty_of_measure_ne_zero
        hx.1.2.2.ne').image _)⟩
  have hin : e.symm '' Y ⊆ X := by simp [Y,image_image]
  have hl := OuterMotion.eig_le hm hy he' hin ha₀ hd
  have hY (j) (hj : dirichletEig0 Y j < k^2) : j ∈ s := by
    apply D.mem_active.mpr
    exact ((div_lt_iff₀ (sq_pos_of_pos ha₀)).mp ((hl j).trans_lt hj)).trans_le
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha₀.le ha'.le 2) (sq_nonneg k))
  refine ⟨Y,hy,hsub,le_trans ?_ hε.le⟩
  rw [sections_eq hp hy hY]
  apply mul_le_mul_of_nonneg_left _ (c_pos p).le
  refine Finset.sum_le_sum fun j _ => ?_
  unfold modes F
  gcongr
  exact hl j

end Stacks.Boxes
