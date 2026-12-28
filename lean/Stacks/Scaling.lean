-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.HalfScale

@[expose] public section
noncomputable section
open MeasureTheory Set Drum
open scoped ContDiff Pointwise

namespace Stacks.Scaling

variable {d : ℕ} {k : ℝ} {U V : Set (Euc d)}

/-- Pull a smooth compactly supported trial back along a nonzero scalar
map whose preimage of `U` is contained in `V`. -/
theorem test_comp_smul (hk : k ≠ 0) {v : Euc d → ℝ} (hv : v ∈ testFunctions U)
    (hUV : ∀ x, k • x ∈ U → x ∈ V) :
    (fun x => v (k • x)) ∈ testFunctions V := by
  have hd : ContDiff ℝ (∞ : WithTop ℕ∞) (fun x : Euc d => k • x) := by fun_prop
  refine ⟨hv.1.comp hd, hv.2.1.comp_smul hk, ?_⟩
  intro x hx
  exact hUV x (hv.2.2 (tsupport_comp_subset_preimage v hd.continuous hx))

/-- The Jacobian for the integral over the dilated set. -/
theorem setIntegral_dilateSet (hk : 0 < k) (U : Set (Euc d)) (f : Euc d → ℝ) :
    (∫ x in dilateSet k U, f (k⁻¹ • x)) = k ^ d * ∫ x in U, f x := by
  have hset : k⁻¹ • dilateSet k U = U := by
    ext x
    rw [mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hk.ne'), inv_inv]
    change k⁻¹ • k • x ∈ U ↔ x ∈ U
    rw [inv_smul_smul₀ hk.ne']
  have h := Measure.setIntegral_comp_smul_of_pos volume f (dilateSet k U) (inv_pos.mpr hk)
  rwa [hset, finrank_euclideanSpace_fin, inv_pow, inv_inv, smul_eq_mul] at h

/-- The gradient contributes the inverse square of the dilation in
addition to the volume factor. -/
theorem energy_dilate (hk : 0 < k) (v : Euc d → ℝ) :
    energy (fun x => v (k⁻¹ • x)) = k ^ d * (k⁻¹ ^ 2 * energy v) := by
  have hgrad (x : Euc d) :
      gradSq (fun y => v (k⁻¹ • y)) x = k⁻¹ ^ 2 * gradSq v (k⁻¹ • x) := by
    unfold gradSq pd
    rw [Finset.mul_sum, fderiv_comp_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact mul_pow k⁻¹ (pd i v (k⁻¹ • x)) 2
  unfold energy
  simp_rw [hgrad]
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume (gradSq v) hk.le,
    finrank_euclideanSpace_fin, smul_eq_mul, mul_left_comm]

/-- Both parts of the variational cost scale by the same factor once
the original time is divided by the square of the dilation. -/
theorem cost_dilateSet (hk : 0 < k) (U : Set (Euc d)) (s : ℝ) (v : Euc d → ℝ) :
    cost (dilateSet k U) s (fun x => v (k⁻¹ • x)) = k ^ d * cost U (s / k^2) v := by
  unfold cost
  rw [setIntegral_dilateSet hk U (fun x => (1 - v x)^2), energy_dilate hk,
    div_eq_mul_inv, inv_pow]
  ring

end Stacks.Scaling

namespace Stacks.Half

open Stacks.Scaling

/-- Transport trials in both directions before taking the infimum on the
smooth Dirichlet core. No minimizer or boundary regularity is needed. -/
theorem dilated_loss (A : Domain) {k : ℝ} (hk : 0 < k) {s : ℝ} (hs : 0 < s) :
    (dilated A hk).loss s = k ^ A.dim * A.loss (s / k^2) := by
  change loss (dilateSet k A.carrier) s = k ^ A.dim * loss A.carrier (s / k^2)
  have hkd := pow_pos hk A.dim
  apply le_antisymm
  · rw [← div_le_iff₀' hkd]
    refine le_loss fun v hv => (div_le_iff₀' hkd).mpr ?_
    rw [← cost_dilateSet hk]
    exact loss_le_cost hs.le (test_comp_smul (inv_ne_zero hk.ne') hv (fun _ hx => hx))
  · refine le_loss fun w hw => ?_
    have hv : (fun x => w (k • x)) ∈ testFunctions A.carrier := by
      refine test_comp_smul hk.ne' hw ?_
      intro x hx
      change k⁻¹ • k • x ∈ A.carrier at hx
      rwa [inv_smul_smul₀ hk.ne'] at hx
    have h := mul_le_mul_of_nonneg_left (loss_le_cost (div_nonneg hs.le (sq_nonneg k)) hv)
      hkd.le
    rw [← cost_dilateSet hk] at h
    simpa only [smul_inv_smul₀ hk.ne'] using h

/-- Normalization by volume cancels the Jacobian in the loss. -/
theorem dilated_fraction (A : Domain) {k : ℝ} (hk : 0 < k) {s : ℝ} (hs : 0 < s) :
    (dilated A hk).fraction s = A.fraction (s / k^2) := by
  unfold Domain.fraction
  rw [dilated_loss A hk hs]
  change _ / vol (dilateSet k A.carrier) = _ / vol A.carrier
  rw [vol_dilateSet hk, mul_div_mul_left _ _ (pow_pos hk A.dim).ne']

/-- The closed count at unit frequency in the dilation gives the original
relative deficit at frequency `k`, including ties. -/
theorem dilated_relative (A : Domain) {k : ℝ} (hk : 0 < k) :
    (dilated A hk).relative 1 = A.relative k := by
  simp only [Domain.relative, Domain.deficit, Domain.size, dilated, vol_dilateSet hk,
    dirichletCount_dilateSet hk, one_pow, mul_one]
  conv_rhs =>
    rw [div_mul_eq_div_div, ← mul_div_mul_left _ _ (pow_pos hk A.dim).ne',
      mul_sub, mul_div_cancel₀ _ (pow_pos hk A.dim).ne']

/-- Dilation commutes with restriction to either block of the same
permutation of coordinates. -/
theorem dilated_splits {U A B : Domain} (h : U.Splits A B) {k : ℝ} (hk : 0 < k) :
    (dilated U hk).Splits (dilated A hk) (dilated B hk) := by
  obtain ⟨hd, e, he⟩ := h
  exact ⟨hd, e, fun z => he (k⁻¹ • z)⟩

end Stacks.Half
end
