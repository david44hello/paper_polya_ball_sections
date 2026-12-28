-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.Flatten

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Metric
open scoped ContDiff RealInnerProductSpace NNReal
namespace Stacks.Short
variable {d : ℕ} {f : Euc d → ℝ} {e x a : Euc d} {b m r : ℝ}

/-- Uniform forward derivatives, measured before changing coordinates. -/
theorem flatten_bound (hf : ContDiff ℝ ∞ f) (he : ‖e‖ = 1) (hm : 0 < m)
    (hb : m ≤ b) (n : ℕ) (x : Euc d) :
    ‖iteratedFDeriv ℝ n (flatten f e b) x‖ ≤
      2 * ‖iteratedFDeriv ℝ n (id : Euc d → Euc d) x‖ +
      m⁻¹ * ‖iteratedFDeriv ℝ n f x‖ := by
  let L : Euc d →L[ℝ] ℝ := innerSL ℝ e
  let M := (ContinuousLinearMap.id ℝ ℝ).smulRight e
  have hl : ‖L‖ = 1 := ((InnerProductSpace.toDual ℝ _).norm_map e).trans he
  have hM : ‖M‖ = 1 := by
    unfold M
    rw [ContinuousLinearMap.norm_smulRight_apply,ContinuousLinearMap.norm_id,he,one_mul]
  have hx : ContDiffAt ℝ (n : ℕ) (id : Euc d → Euc d) x := contDiffAt_id
  have h₁ : ContDiffAt ℝ (n : ℕ) f x := (hf.of_le (by simp)).contDiffAt
  have h₂ : ContDiffAt ℝ (n : ℕ) (b⁻¹ • f) x := contDiffAt_const.smul h₁
  have h₃ : ContDiffAt ℝ (n : ℕ) (L ∘ id) x := L.contDiff.contDiffAt
  have h₄ : ContDiffAt ℝ (n : ℕ) (correction f e b) x := h₂.sub h₃
  have h₅ := (L.norm_iteratedFDeriv_comp_left hx (n := n) le_rfl)
  rw [hl,one_mul] at h₅
  have h₆ := M.norm_iteratedFDeriv_comp_left h₄ (n := n) le_rfl
  rw [hM,one_mul] at h₆
  have hh : ‖iteratedFDeriv ℝ n (correction f e b) x‖ ≤
      m⁻¹ * ‖iteratedFDeriv ℝ n f x‖ + ‖iteratedFDeriv ℝ n id x‖ := by
    change ‖iteratedFDeriv ℝ n (b⁻¹ • f - L ∘ id) x‖ ≤ _
    rw [iteratedFDeriv_sub_apply h₂ h₃,iteratedFDeriv_const_smul_apply h₁]
    refine (norm_sub_le _ _).trans (add_le_add ?_ h₅)
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr (hm.trans_le hb)).le]
    exact mul_le_mul_of_nonneg_right (by simpa only [one_div] using one_div_le_one_div_of_le hm hb)
      (norm_nonneg _)
  change ‖iteratedFDeriv ℝ n (id + M ∘ correction f e b) x‖ ≤ _
  rw [iteratedFDeriv_add_apply hx (M.contDiff.contDiffAt.comp x h₄)]
  refine (norm_add_le _ _).trans ?_
  linarith only [h₆,hh]

end Stacks.Short
