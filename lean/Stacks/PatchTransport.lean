-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PatchMotion

@[expose] public noncomputable section

open Drum Set Metric MeasureTheory Filter Topology
open scoped ContDiff

namespace Stacks.Stretch.Motion

variable {d : ℕ} {U V : Domain d} (M : Motion U V) {f : Euc d → ℝ}

theorem d_back (hf : ContDiff ℝ ∞ f) (a : Euc d) :
    fderiv ℝ (f ∘ M.e.symm) a = (fderiv ℝ f (M.e.symm a)).comp (M.R a) :=
  ((hf.differentiable (by simp) _).hasFDerivAt.comp a
    (M.backward.differentiable (by simp) _).hasFDerivAt).fderiv

theorem back_defines (hf : Defines U f) : Defines V (f ∘ M.e.symm) := by
  refine ⟨hf.1.comp M.backward, ?_, ?_⟩
  · exact M.image.symm.trans ((M.e.image_eq_preimage_symm U).trans
      (congrArg (fun S => M.e.symm ⁻¹' S) hf.2.1))
  intro z hz h
  rw [← M.image,← M.e.image_frontier,M.e.image_eq_preimage_symm] at hz
  apply hf.2.2 _ hz
  rw [M.d_back hf.1] at h
  apply ContinuousLinearMap.ext
  intro v
  have he := DFunLike.congr_fun h (M.A z v)
  rw [ContinuousLinearMap.comp_apply,M.left] at he
  exact he

theorem volume_bound {S : Set (Euc d)} (hm : MeasurableSet S) (hb : Bornology.IsBounded S) :
    vol (M.e '' S) ≤ 2 * vol S := by
  have hchange := integral_image_eq_integral_abs_det_fderiv_smul volume
    hm (fun z _ => (M.forward.differentiable (by simp) z).hasFDerivAt.hasFDerivWithinAt)
    M.e.injective.injOn (fun _ => (1:ℝ))
  have he : vol (M.e '' S) = ∫ z in S, |(fderiv ℝ M.e z).det| := by
    simpa [vol,Measure.real] using hchange
  rw [he,← Real.norm_of_nonneg (integral_nonneg (fun _ => abs_nonneg _))]
  exact norm_setIntegral_le_of_norm_le_const hb.measure_lt_top
    (fun z _ => by rw [Real.norm_of_nonneg (abs_nonneg _)]; exact M.jac z)

theorem layer_bound (hd : IsBoundedPosOpen U) (hf : Defines U f) (t : ℝ) :
    vol (strip V (f ∘ M.e.symm) t) ≤ 2 * vol (strip U f t) := by
  have he : strip V (f ∘ M.e.symm) t = M.e '' strip U f t := by
    rw [M.e.image_eq_preimage_symm]
    exact congrArg (fun S => strip S (f ∘ M.e.symm) t)
      (M.image.symm.trans (M.e.image_eq_preimage_symm U))
  rw [he]
  exact M.volume_bound (strip_measurable hd.1 hf t) (hd.2.1.subset fun _ hz => hz.1)

theorem pull_norm {R : ℝ} {x : Euc d} (hx : x ∈ closedBall (0 : Euc d) R) :
    M.e.symm x ∈ closedBall (0 : Euc d) (R+1) := by
  have he := M.disp (M.e.symm x)
  rw [M.e.apply_symm_apply,norm_sub_rev,← dist_eq_norm] at he
  rw [mem_closedBall]
  linarith [mem_closedBall.mp hx,dist_triangle (M.e.symm x) x 0]

include M in
theorem movement {R : ℝ} (hR : closure U ⊆ closedBall (0 : Euc d) R) {x : Euc d}
    (hx : x ∈ closure V) : x ∈ closedBall (0 : Euc d) (R+1) := by
  rw [← M.image,← M.e.image_closure] at hx
  obtain ⟨z,hz,rfl⟩ := hx
  rw [mem_closedBall]
  have he := M.disp z
  rw [← dist_eq_norm] at he
  linarith [mem_closedBall.mp (hR hz), dist_triangle (M.e z) z 0]

theorem variation {K L : ℝ} {B : Set (Euc d)} (hf : ContDiff ℝ ∞ f)
    (hK : 0 ≤ K) (hL : 0 ≤ L)
    (h₁ : ∀ a ∈ B, ‖fderiv ℝ f a‖ ≤ K)
    (h₂ : ∀ a ∈ B, ∀ b ∈ B, ‖fderiv ℝ f a - fderiv ℝ f b‖ ≤ L * dist a b)
    {a b : Euc d} (ha : M.e.symm a ∈ B) (hb : M.e.symm b ∈ B) :
    ‖fderiv ℝ (f ∘ M.e.symm) a - fderiv ℝ (f ∘ M.e.symm) b‖ ≤
      (4 * L + 8 * K) * dist a b := by
  let T := fun z => fderiv ℝ f (M.e.symm z)
  have he : (T a).comp (M.R a) - (T b).comp (M.R b) =
      (T a - T b).comp (M.R a) + (T b).comp (M.R a - M.R b) := by
    rw [ContinuousLinearMap.sub_comp,ContinuousLinearMap.comp_sub]
    abel
  have hT : ‖T a - T b‖ ≤ L * (2 * dist a b) :=
    (h₂ _ ha _ hb).trans (mul_le_mul_of_nonneg_left
      (by simpa using M.reverse_lip.dist_le_mul a b) hL)
  rw [M.d_back hf,M.d_back hf,he]
  refine (norm_add_le _ _).trans ?_
  have hA := (ContinuousLinearMap.opNorm_comp_le (T a - T b) (M.R a)).trans
    (mul_le_mul hT (M.reverse_norm a) (norm_nonneg _) (by positivity))
  have hB := (ContinuousLinearMap.opNorm_comp_le (T b) (M.R a - M.R b)).trans
    (mul_le_mul (h₁ _ hb) (M.reverse_variation a b) (norm_nonneg _) hK)
  exact (add_le_add hA hB).trans_eq (by ring)

end Stacks.Stretch.Motion
