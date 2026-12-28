-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.ShortUnits

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Metric
open scoped ContDiff RealInnerProductSpace
namespace Stacks.Short
variable {d : ℕ} {σ : ℝ}

/-- A patch is either away from the wall or has one direction transverse
to every local level set, including points on both sides of the wall. -/
def Oriented (D : Set (Euc d)) (f : Euc d → ℝ) (a : Euc d) (r m : ℝ) :=
  Disjoint (ball a (6*r)) (frontier D) ∨
    ∃ (e : Euc d) (b : ℝ), ‖e‖ = 1 ∧ m ≤ b ∧ ∀ z ∈ ball a (6*r),
      ‖fderiv ℝ f z - b • (innerSL ℝ e)‖ ≤ b/2

private theorem peak (T : Euc d →L[ℝ] ℝ) (hp : 0 < ‖T‖) :
    ∃ e, ‖e‖ = 1 ∧ T = ‖T‖ • (innerSL ℝ e) := by
  let x := (InnerProductSpace.toDual ℝ _).symm T
  have hx : ‖x‖ = ‖T‖ := (InnerProductSpace.toDual ℝ _).symm.norm_map _
  refine ⟨‖T‖⁻¹ • x,?_,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg (by positivity),hx,inv_mul_cancel₀ hp.ne']
  have he : InnerProductSpace.toDual ℝ _ x = T := (InnerProductSpace.toDual ℝ _).apply_symm_apply _
  ext u
  change T u = ‖T‖ * ⟪‖T‖⁻¹ • x,u⟫
  rw [real_inner_smul_left,mul_inv_cancel_left₀ hp.ne']
  exact DFunLike.congr_fun he.symm u

namespace Problem
variable (P : Problem d σ)

theorem oriented (hs : 0 < σ) {C r : ℝ} (hc : 0 < C) (hr : r ≤ 1/20)
    (hl : C * (12*r) ≤ σ/8)
    (h : ∀ z : Euc d, ‖z‖ ≤ 6 → ‖iteratedFDeriv ℝ 2 P.defining z‖ ≤ C)
    (a : Euc d) (ha : ‖a‖ ≤ 21/4) :
    Oriented P.domainInUnits P.defining a r (σ/8) := by
  by_cases H : Disjoint (ball a (6*r)) (frontier P.domainInUnits)
  · exact .inl H
  obtain ⟨x,hx,hw⟩ := Set.not_disjoint_iff.mp H
  have small (z : Euc d) (hz : z ∈ ball a (6*r)) : ‖z‖ ≤ 6 := by
    linarith [mem_ball.mp hz,norm_sub_norm_le z a,dist_eq_norm z a]
  have hf := P.floor hs _ (small x hx) hw
  obtain ⟨e,he,heq⟩ := peak _ (lt_of_lt_of_le (by positivity) hf)
  refine .inr ⟨e,_,he,(by linarith : σ/8 ≤ ‖fderiv ℝ P.defining x‖),fun z hz => ?_⟩
  have hd : ContDiff ℝ ∞ (fderiv ℝ P.defining) := P.smooth_defining.fderiv_right (by simp)
  have hb (y : Euc d) (hy : y ∈ ball a (6*r)) :
      ‖fderiv ℝ (fderiv ℝ P.defining) y‖ ≤ C := by
    rw [← norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv]
    exact h y (small _ hy)
  have hh := (convex_ball a (6*r)).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => hd.differentiable (by simp) y) hb hz hx
  have ht : dist x z ≤ 12*r := by linarith [dist_triangle_right x z a,mem_ball.mp hx,mem_ball.mp hz]
  rw [← dist_eq_norm x z] at hh
  rw [← heq,norm_sub_rev]
  exact hh.trans ((mul_le_mul_of_nonneg_left ht hc.le).trans (by linarith))

theorem common_large (hs : 0 < σ) (hl : 20*σ ≤ 1)
    {p : ℕ → Problem d σ} (hu : Uniform p) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1/20 ∧ ∀ᶠ j in atTop, ∀ a : Euc d, ‖a‖ ≤ 21/4 →
      Oriented (p j).domainInUnits (p j).defining a r (σ/8) := by
  obtain ⟨C,hC⟩ := hu.1 2
  let L := max C 1
  have hp : 0 < L := zero_lt_one.trans_le (le_max_right _ _)
  let r := min (1/20) (σ/(96*L))
  have hr : r ≤ 1/20 := min_le_left _ _
  have hh := (le_div_iff₀ (show 0 < 96*L by positivity)).mp
    (show r ≤ σ/(96*L) from min_le_right _ _)
  refine ⟨r,by unfold r;positivity,hr,?_⟩
  filter_upwards [hC] with j hj
  exact (p j).oriented hs hp hr (by linarith) fun z hz =>
    ((p j).power_bound hs hl 2 hj z hz).trans (le_max_left _ _)

theorem common (hs : 0 < σ) (hl : 20*σ ≤ 1)
    {p : ℕ → Problem d σ} (hu : Uniform p) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1/20 ∧ ∀ᶠ j in atTop, ∀ a : Euc d, ‖a‖ ≤ 5 →
      Oriented (p j).domainInUnits (p j).defining a r (σ/8) := by
  obtain ⟨r,hr,hl,h⟩ := common_large hs hl hu
  exact ⟨r,hr,hl,h.mono fun j hj a ha => hj a (by linarith)⟩

end Problem
end Stacks.Short
