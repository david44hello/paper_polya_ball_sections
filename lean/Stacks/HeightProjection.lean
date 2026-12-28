-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.Flatten

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Metric
open scoped ContDiff RealInnerProductSpace NNReal
namespace Stacks.Short
variable {d : ℕ} {f : Euc d → ℝ} {e x a : Euc d} {b m r : ℝ}


/-- Orthogonal projection onto the plane perpendicular to e. -/
def dropAxis (e x : Euc d) := x - ⟪e,x⟫ • e

theorem drop_normal (he : ‖e‖ = 1) (x : Euc d) : ⟪e,dropAxis e x⟫ = 0 := by
  rw [dropAxis,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,he]
  ring

theorem drop_idem (he : ‖e‖ = 1) (x : Euc d) : dropAxis e (dropAxis e x) = dropAxis e x := by
  rw [dropAxis,drop_normal he,zero_smul,sub_zero]

theorem drop_close (he : ‖e‖ = 1) (x y : Euc d) :
    dist (dropAxis e x) (dropAxis e y) ≤ dist x y := by
  have hd : ‖dropAxis e (x-y)‖ ≤ ‖x-y‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),dropAxis,norm_sub_sq_real,
      norm_smul,he,mul_one,real_inner_smul_right,Real.norm_eq_abs,sq_abs,
      real_inner_comm e (x-y)]
    nlinarith [sq_nonneg ⟪e,x-y⟫]
  rw [dist_eq_norm,dist_eq_norm]
  refine le_trans (le_of_eq (congrArg norm ?_)) hd
  rw [dropAxis,dropAxis,dropAxis,inner_sub_right,sub_smul]
  abel

theorem drop_flatten (he : ‖e‖ = 1) (f : Euc d → ℝ) (b : ℝ) (x : Euc d) :
    dropAxis e (flatten f e b x) = dropAxis e x := by
  unfold dropAxis flatten
  rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,he,one_pow,
    mul_one,add_smul]
  abel

theorem zero_height {g : Euc d → Euc d} {D : Set (Euc d)} {S : Set (Euc d)}
    (gc : Continuous g) (h : ∀ z ∈ S, z ∈ D ↔ 0 < ⟪e,g z⟫)
    (hx : x ∈ frontier D) (hs : S ∈ 𝓝 x) : ⟪e,g x⟫ = 0 := by
  have ht : Continuous (fun z => ⟪e,g z⟫) := continuous_const.inner gc
  apply le_antisymm
  · by_contra! hv
    exact hx.2 (mem_interior_iff_mem_nhds.mpr (show ∀ᶠ z in 𝓝 x, z ∈ D from
      ((eventually_mem_set.mpr hs).and (ht.continuousAt.eventually (lt_mem_nhds hv))).mono
        fun z hz => (h z hz.1).mpr hz.2))
  by_contra! hv
  obtain ⟨z,hz,h₁,h₂⟩ := ((mem_closure_iff_frequently.mp hx.1).and_eventually
    ((eventually_mem_set.mpr hs).and (ht.continuousAt.eventually (gt_mem_nhds hv)))).exists
  exact (h z h₁ |>.mp hz).not_ge h₂.le

end Stacks.Short
