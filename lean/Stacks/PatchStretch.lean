-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PatchScale
public import Stacks.BoundedAxis

@[expose] public noncomputable section

open Drum Set Metric
open scoped ContDiff

namespace Stacks.Stretch
namespace Test
variable {d : ℕ} (x : Test d) {f : Euc d → ℝ} {B : Set (Euc d)} {L σ : ℝ}

theorem inverse_bound : ‖x.A.symm.toContinuousLinearMap‖ ≤ x.short⁻¹ := by
  have hd := x.hd
  apply ContinuousLinearMap.opNorm_le_bound _ (inv_pos.mpr x.short_pos).le
  intro v
  rw [le_inv_mul_iff₀ x.short_pos]
  have hlo := Bounded.lower_on_head x.A.toContinuousLinearMap ⟨d-1,by omega⟩
    (x.A.symm v) (by intro j hj; change d-1 < j.val at hj; omega)
  change x.short * ‖x.A.symm v‖ ≤ ‖x.A (x.A.symm v)‖ at hlo
  rw [x.A.apply_symm_apply] at hlo
  exact hlo

theorem inverse_dist (a b : Euc d) : dist (x.A.symm a) (x.A.symm b) ≤ x.short⁻¹ * dist a b := by
  rw [dist_eq_norm, ← map_sub,dist_eq_norm]
  exact (x.A.symm.toContinuousLinearMap.le_opNorm _).trans
    (mul_le_mul_of_nonneg_right x.inverse_bound (norm_nonneg _))

def pull (f : Euc d → ℝ) (z : Euc d) := x.short^2 * f (x.A.symm z)

theorem d_pull (hf : ContDiff ℝ ∞ f) (z : Euc d) :
    fderiv ℝ (x.pull f) z =
      x.short^2 • (fderiv ℝ f (x.A.symm z)).comp x.A.symm.toContinuousLinearMap :=
  (((hf.differentiable (by simp) _).hasFDerivAt.comp z
    x.A.symm.hasFDerivAt).const_mul (x.short^2)).fderiv

theorem pull_defines (hf : Defines x.U f) : Defines x.D (x.pull f) := by
  have hs := sq_pos_of_pos x.short_pos
  refine ⟨contDiff_const.mul (hf.1.comp x.A.symm.contDiff), ?_, ?_⟩
  · rw [D,x.A.image_eq_preimage_symm,hf.2.1]
    ext z
    exact (mul_pos_iff_of_pos_left hs).symm
  intro z hz he
  have hh : x.A '' frontier x.U = frontier x.D := x.A.toHomeomorph.image_frontier _
  rw [← hh,x.A.image_eq_preimage_symm] at hz
  rw [x.d_pull hf.1] at he
  apply hf.2.2 _ hz
  ext v
  have h := DFunLike.congr_fun he (x.A v)
  simpa [hs.ne'] using h

/-- The shortest-axis normalization keeps exactly the same first derivative
Lipschitz constant, even when the largest singular value is unbounded. -/
theorem pull_collar (H : Collar x.U f B L) :
    Collar x.D (x.pull f) (x.A.symm ⁻¹' B) L := by
  refine ⟨x.pull_defines H.defines, ?_, H.convex.linear_preimage x.A.symm.toLinearEquiv.toLinearMap,
    H.nonneg, ?_⟩
  · have hh : x.A '' closure x.U = closure x.D := x.A.toHomeomorph.image_closure _
    rw [← hh,x.A.image_eq_preimage_symm]
    exact preimage_mono H.includes
  intro a ha b hb
  rw [x.d_pull H.defines.1, x.d_pull H.defines.1, ← smul_sub, ← ContinuousLinearMap.sub_comp,
    norm_smul,Real.norm_of_nonneg (sq_nonneg _)]
  have hs := x.short_pos
  have hl := H.nonneg
  calc
    _ ≤ x.short^2 * ((L * (x.short⁻¹ * dist a b)) * x.short⁻¹) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      exact mul_le_mul ((H.lip _ ha _ hb).trans (mul_le_mul_of_nonneg_left
        (x.inverse_dist a b) hl)) x.inverse_bound (norm_nonneg _) (by positivity)
    _ = L * dist a b := by field_simp

def field (f : Euc d → ℝ) (z : Euc d) := gauge (x.pull f) z / x.short

theorem field_pos (hf : Defines x.U f) (z : Euc d) (hz : z ∈ closure x.D) :
    0 < x.field f z := div_pos (gauge_pos (x.pull_defines hf) hz) x.short_pos

theorem field_eq (f : Euc d → ℝ) (z : Euc d) :
    x.short * x.field f z = gauge (x.pull f) z :=
  mul_div_cancel₀ _ x.short_pos.ne'

theorem field_slow (H : Collar x.U f B L) (hs : 0 < σ) (hl : 20 * σ * (1+L) ≤ 1) :
    Patch.Slow (closure x.D) (fun z => σ * (x.short * x.field f z)) := by
  simp_rw [x.field_eq]
  exact (x.pull_collar H).slow hs hl

theorem partition_exists (hu : Smooth x.U) (H : Collar x.U f B L)
    (hs : 0 < σ) (hl : 20 * σ * (1+L) ≤ 1) :
    ∃ F : PatchGrid x, F.g = x.field f ∧ F.σ = σ ∧
      Patch.Slow (closure x.D) (fun z => F.σ * (x.short * F.g z)) := by
  have h : 5 * σ ≤ 1 := by linarith [mul_nonneg hs.le H.nonneg]
  obtain ⟨F,hg,hσ⟩ := make_grid x hu (x.field_pos H.defines) hs h
  exact ⟨F,hg,hσ,by rw [hg,hσ]; exact x.field_slow H hs hl⟩

end Test
end Stacks.Stretch
