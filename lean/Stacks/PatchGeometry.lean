-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PatchTransport

@[expose] public noncomputable section

open Drum Set Metric MeasureTheory Filter Topology
open scoped ContDiff

namespace Stacks.Stretch
variable {d : ℕ} {U V : Domain d} {f : Euc d → ℝ}

theorem uniform_geometry (hu : IsBoundedPosOpen U) (hf : Defines U f) :
    ∃ L G C σ : ℝ, Size L G C σ ∧ ∀ V : Domain d, ∀ M : Motion U V,
      vol U/2 ≤ vol V → ∃ D : Geometry V L G C, D.f = f ∘ M.e.symm := by
  obtain ⟨R,hR⟩ := hu.2.1.closure.subset_closedBall (0 : Euc d)
  let B := closedBall (0 : Euc d) (R+1+1)
  let S := closedBall (0 : Euc d) (R+1+1+1)
  have hs : IsCompact S := isCompact_closedBall _ _
  have hdf : ContDiff ℝ ∞ (fderiv ℝ f) := hf.1.fderiv_right (by simp)
  obtain ⟨K₁,h₁⟩ := hs.exists_bound_of_continuousOn hf.1.continuous.continuousOn
  obtain ⟨K₂,h₂⟩ := hs.exists_bound_of_continuousOn hdf.continuous.continuousOn
  let K := max 0 (max K₁ K₂)
  have hK : 0 ≤ K := le_max_left _ _
  have hk (a) (ha : a ∈ S) : ‖fderiv ℝ f a‖ ≤ K :=
    (h₂ a ha).trans ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨L,hL⟩ := hdf.contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_closedBall _ _) hs
  have hd (a) (ha : a ∈ S) (b) (hb : b ∈ S) :
      ‖fderiv ℝ f a - fderiv ℝ f b‖ ≤ L * dist a b := by
    rw [← dist_eq_norm]
    exact hL.dist_le_mul a ha b hb
  obtain ⟨C,hC,layer⟩ := strip_bound hu hf
  have hv := vol_pos hu
  have hl : 0 ≤ (4 : ℝ) * L + 8*K := by positivity
  obtain ⟨σ,hσ⟩ := choose_size hl (show 0 < 2*K+1 by positivity)
    (show 0 < (4*C+1) / vol U by positivity)
  refine ⟨_,_,_,_,hσ, fun V M hV => ?_⟩
  have sub : closure V ⊆ B := fun _ ha =>
    closedBall_subset_closedBall (le_add_of_nonneg_right zero_le_one) (M.movement hR ha)
  have pull (a) (ha : a ∈ B) : M.e.symm a ∈ S := M.pull_norm ha
  have H : Collar V (f ∘ M.e.symm) B (4 * L + 8*K) :=
    ⟨M.back_defines hf,sub,convex_closedBall _ _,hl,
      fun a ha b hb => M.variation hf.1 hK L.coe_nonneg hk hd (pull a ha) (pull b hb)⟩
  refine ⟨⟨_,_,H,?_,?_,?_⟩,rfl⟩
  · intro a ha b hb
    apply mem_closedBall.mpr
    linarith [mem_closedBall.mp (M.movement hR ha),Metric.mem_ball.mp hb,dist_triangle b a 0]
  · intro a ha
    have hm := pull a (sub ha)
    have he : f (M.e.symm a) ≤ K := by
      have HH := h₁ _ hm
      rw [Real.norm_eq_abs] at HH
      exact (le_abs_self _).trans (HH.trans
        ((le_max_left _ _).trans (le_max_right _ _)))
    have ht : ‖fderiv ℝ (f ∘ M.e.symm) a‖ ≤ K * 2 := by
      rw [M.d_back hf.1]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (hk _ hm) (M.reverse_norm _) (norm_nonneg _) hK)
    rw [Function.comp_apply]
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) ht 2]
  · intro t ht
    refine (M.layer_bound hu hf t).trans ?_
    have hc := mul_le_mul_of_nonneg_left hV (show 0 ≤ (4*C+1)/vol U by positivity)
    have he : (4*C+1)/vol U * (vol U/2) = (4*C+1)/2 := by field_simp
    rw [he] at hc
    exact (mul_le_mul_of_nonneg_left (layer t ht) (by norm_num : (0:ℝ) ≤ 2)).trans
      (by linarith [mul_le_mul_of_nonneg_right hc ht.le])

end Stacks.Stretch
