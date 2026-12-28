-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.Means
public import Drum.Proofs.Scale

@[expose] public section
open Drum MeasureTheory
noncomputable section
namespace Stacks.Crude

/-- Each mode counted at E, including a tie, contributes at least F - E
to the first Riesz sum at F. -/
theorem count_mul_le_first (B : Domain) {E F : ℝ} (hEF : E ≤ F) :
    (dirichletCount B.carrier E : ℝ) * (F - E) ≤ rieszMean 1 B.carrier F := by
  classical
  let S (t : ℝ) := (finite_spectrum B.hd B.good t).toFinset
  have mem (t : ℝ) (j : ℕ) : j ∈ S t ↔ dirichletEig0 B.carrier j ≤ t :=
    Set.Finite.mem_toFinset _
  have hne := B.inhabited_set.ne_empty
  rw [dirichletCount, ite_eq_right hne,
    Set.ncard_eq_toFinset_card _ (finite_spectrum B.hd B.good E),
    rieszMean, ite_eq_right hne]
  simp only [Real.rpow_one]
  rw [tsum_eq_sum (s := S F)]
  · calc
      _ = ∑ _j ∈ S E, (F - E) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ S E, max (F - dirichletEig0 B.carrier j) 0 := by
        refine Finset.sum_le_sum fun j hj => ?_
        exact (sub_le_sub_left ((mem E j).mp hj) F).trans (le_max_left _ _)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
        (fun j hj => (mem F j).mpr (((mem E j).mp hj).trans hEF))
        (fun _ _ _ => le_max_right _ _)
  · intro j hj
    have hgt : F < dirichletEig0 B.carrier j := lt_of_not_ge (mt (mem F j).mpr hj)
    exact max_eq_right (sub_nonpos.mpr hgt.le)

/-- The order-one heat comparison in energy variables. -/
theorem first_bound (B : Domain) {E : ℝ} (hE : 0 < E) :
    rieszMean 1 B.carrier E ≤ weylConst 1 B.dim * E ^ ((B.dim : ℝ) / 2 + 1) * B.size := by
  have hk := Real.sqrt_pos.mpr hE
  have ht := timeScale_pos B.hd zero_le_one hk
  have hdef : 0 ≤ deficit B.carrier 1 E := by
    rw [deficit_sqrt _ _ hE]
    have h := (B.loss_bounds ht.le).1.trans (B.means hk (le_refl 1) ht).1
    simpa only [Domain.meanDeficit, Domain.size, freq, riesz, ite_eq_right one_ne_zero] using h
  rw [deficit, riesz, ite_eq_right one_ne_zero] at hdef
  have hw := weylConst_pos zero_le_one B.dim
  rw [mul_comm _ B.size]
  exact (div_le_iff₀ (by positivity)).mp (sub_nonneg.mp hdef)

/-- The universal closed count estimate of Section B7, with the factor e
absorbed into the volume for the layer integral. -/
theorem count_bound (B : Domain) {E : ℝ} (hE : 0 < E) :
    (dirichletCount B.carrier E : ℝ) ≤
      weylConst 0 B.dim * (Real.exp 1 * B.size) * E ^ ((B.dim : ℝ) / 2) := by
  let a := (B.dim : ℝ) / 2
  have hd : 0 < B.dim := B.hd
  have ha : 0 < a := by unfold a; positivity
  -- Shift the cutoff by E / a, so the Weyl factor 1 / (a + 1)
  -- times the new cutoff equals the increment paid by each counted mode.
  let r := a⁻¹ + 1
  have hr : 0 < r := by unfold r; positivity
  have hrpow : r ^ a ≤ Real.exp 1 := by
    calc
      _ ≤ (Real.exp a⁻¹) ^ a := Real.rpow_le_rpow hr.le (Real.add_one_le_exp _) ha.le
      _ = _ := by rw [← Real.exp_mul, inv_mul_cancel₀ ha.ne']
  have hgap : 0 < E * r - E := by
    rw [show E * r - E = E / a by unfold r; ring]
    exact div_pos hE ha
  have hfactor : (a + 1)⁻¹ * (E * r) = E * r - E := by
    unfold r
    field_simp
    ring
  calc
    _ ≤ weylConst 0 B.dim * (r ^ a * B.size) * E ^ a := by
      apply le_of_mul_le_mul_right _ hgap
      refine ((count_mul_le_first B (sub_pos.mp hgap).le).trans
        (first_bound B (mul_pos hE hr))).trans_eq ?_
      rw [weyl_one, Real.rpow_add (mul_pos hE hr), Real.rpow_one,
        Real.mul_rpow hE.le hr.le, ← hfactor]
      ring
    _ ≤ _ := by
      have hw := weylConst_pos (le_refl 0) B.dim
      have hv := B.size_pos
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hrpow hv.le) hw.le) (Real.rpow_nonneg hE.le _)

/-- Integrate the universal count bound for every positive Riesz order.
At order zero use the closed count itself. -/
theorem riesz_bound (B : Domain) {σ E : ℝ} (hσ : 0 ≤ σ) (hE : 0 < E) :
    Drum.riesz B.carrier σ E ≤
      Real.exp 1 * Drum.weylConst σ B.dim * E ^ ((B.dim : ℝ) / 2 + σ) * B.size := by
  rcases hσ.eq_or_lt with h | hσ
  · subst σ
    rw [riesz, ite_eq_left rfl, add_zero]
    exact (count_bound B hE).trans_eq (by ring)
  rw [riesz, ite_eq_right hσ.ne']
  obtain ⟨hi, he⟩ := layer_count B.hd B.good hσ hE
  have hw : IntervalIntegrable (fun t => layer σ E t *
      (weylConst 0 B.dim * (Real.exp 1 * B.size) * t ^ ((B.dim : ℝ) / 2))) volume 0 E :=
    (layer_int hσ E).mul_continuousOn
      (continuous_const.mul (continuous_id.rpow_const (fun _ => Or.inr (by positivity)))).continuousOn
  rw [← he]
  refine (intervalIntegral.integral_mono_on_of_le_Ioo hE.le hi hw ?_).trans_eq ?_
  · intro t ht
    exact mul_le_mul_of_nonneg_left (count_bound B ht.1)
      (mul_nonneg hσ.le (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _))
  · rw [layer_weyl B.dim _ hσ hE]
    ring

end Stacks.Crude
end
