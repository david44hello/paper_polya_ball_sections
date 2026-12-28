-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.WindowScale

@[expose] public noncomputable section
open Drum Set Filter Topology Metric
open scoped ContDiff

namespace Stacks.Stretch
variable {d : ℕ} {x : ℕ → Test d} {U : Domain d}

theorem lower_bounds {f : Euc d → ℝ} (hf : ContDiff ℝ ∞ f) (hp : 0 ≤ f 0)
    (hn : f 0 + ‖fderiv ℝ f 0‖^2 = 1) {C : ℝ} (hc : 0 < C)
    (h : ∀ z, ‖z‖ ≤ 1 → ‖iteratedFDeriv ℝ 2 f z‖ ≤ C) :
    ∀ z, ‖z‖ ≤ 1 → ‖f z‖ ≤ 2+C ∧ ‖fderiv ℝ f z‖ ≤ 2+C := by
  let B := closedBall (0 : Euc d) 1
  have hb : Convex ℝ B := convex_closedBall _ _
  have hz : (0 : Euc d) ∈ B := mem_closedBall_self zero_le_one
  have hg : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have hd (z) (h' : z ∈ B) : ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ C := by
    rw [← norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv]
    exact h z (by simpa [B,mem_closedBall] using h')
  have h₀ : ‖fderiv ℝ f 0‖ ≤ 1 := by nlinarith
  have h₁ (z) (h' : z ∈ B) : ‖fderiv ℝ f z‖ ≤ 1+C := by
    have hv := hb.norm_image_sub_le_of_norm_fderiv_le
      (fun w _ => hg.differentiable (by simp) w) hd hz h'
    rw [sub_zero] at hv
    have hle : ‖z‖ ≤ 1 := by simpa [B,mem_closedBall] using h'
    linarith [norm_sub_norm_le (fderiv ℝ f z) (fderiv ℝ f 0),mul_le_mul_of_nonneg_left hle hc.le]
  intro z h'
  have hm : z ∈ B := by simpa [B,mem_closedBall] using h'
  have hv := hb.norm_image_sub_le_of_norm_fderiv_le
    (fun w _ => hf.differentiable (by simp) w) h₁ hz hm
  rw [sub_zero] at hv
  have ho : ‖f 0‖ ≤ 1 := by rw [Real.norm_of_nonneg hp]; linarith [sq_nonneg ‖fderiv ℝ f 0‖]
  constructor <;> linarith [norm_sub_norm_le (f z) (f 0),
    mul_le_mul_of_nonneg_left h' (show 0 ≤ 1+C by positivity),h₁ z hm]

namespace Atlas
variable (A : Atlas x U)

theorem higher (n : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ j in atTop, ∀ i : Fin (A.P j).n, ∀ z : Euc d, ‖z‖ ≤ 1 →
      ‖iteratedFDeriv ℝ (n+2) ((A.grid j).scaled i) z‖ ≤ K := by
  obtain ⟨C,hc,hh⟩ := A.uniform (n+2) A.G
  refine ⟨C * A.G^n,mul_pos hc (pow_pos A.size.bound _),?_⟩
  filter_upwards [hh] with j hj
  intro i z hz
  let g := (A.P j).scale i
  have hp : 0 < g := (A.P j).positive i
  have hg : g ≤ A.G := (A.grid j).scale_bound i
  have h₁ : ‖g • z‖ ≤ A.G := by
    rw [norm_smul,Real.norm_of_nonneg hp.le]
    exact (mul_le_of_le_one_right hp.le hz).trans hg
  exact (derivative_scale (A.grid j).data.collar.defines.1 ((x j).A.symm ((A.P j).center i))
    _ (x j).reverse_norm hp z n).trans (mul_le_mul (hj i _ h₁)
      (pow_le_pow_left₀ hp.le hg n) (pow_pos hp _).le hc.le)

theorem derivatives (n : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ j in atTop, ∀ i : Fin (A.P j).n, ∀ z : Euc d, ‖z‖ ≤ 1 →
      ‖iteratedFDeriv ℝ n ((A.grid j).scaled i) z‖ ≤ K := by
  obtain ⟨C,hc,h⟩ := A.higher 0
  by_cases hn : 2 ≤ n
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_comm]
    exact A.higher m
  refine ⟨2+C,by positivity,?_⟩
  filter_upwards [h] with j hj
  intro i z hz
  let Q := A.grid j
  have hp : 0 ≤ Q.scaled i 0 := by
    rw [Q.scaled_eq i]
    dsimp only
    rw [smul_zero,add_zero]
    exact mul_nonneg (inv_nonneg.mpr (sq_nonneg _))
      (side ((x j).pull_defines Q.data.collar.defines) (Q.frame.net.mem i))
  have hl := lower_bounds (Q.scaled_smooth i) hp (Q.normalized i) hc (hj i) z hz
  rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
  · rw [norm_iteratedFDeriv_zero]; exact hl.1
  rw [norm_iteratedFDeriv_one]; exact hl.2

end Atlas
end Stacks.Stretch
