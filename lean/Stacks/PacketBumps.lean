-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.Core
public import Drum.Analysis

@[expose] public noncomputable section
open Drum MeasureTheory Set Filter Topology Metric

namespace Stacks.Packets

/-- Normalize the bump of outer radius `r` by the square root of its mass. -/
private theorem normalized_bump (d : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ v : Euc d → ℝ, v ∈ testFunctions univ ∧ tsupport v ⊆ closedBall 0 r ∧
      (∫ x, v x ^ 2) = 1 := by
  let b : ContDiffBump (0 : Euc d) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hb : ⇑b ∈ testFunctions univ :=
    ⟨b.contDiff, b.hasCompactSupport, subset_univ _⟩
  have hm : 0 < mass b := by
    have hs : HasCompactSupport (fun x => b x ^ 2) :=
      b.hasCompactSupport.comp_left (g := fun t : ℝ => t ^ 2) (by simp)
    have h0 : b 0 = 1 := b.one_of_mem_closedBall (mem_closedBall_self b.rIn_pos.le)
    exact (b.continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_ne_zero hs
      (fun _ => sq_nonneg _) (show b 0 ^ 2 ≠ 0 by simp [h0])
  let a := (Real.sqrt (mass b))⁻¹
  refine ⟨a • ⇑b, (testFunctions univ).smul_mem a hb, ?_, ?_⟩
  · refine (tsupport_smul_subset_right (fun _ => a) ⇑b).trans ?_
    rw [b.tsupport_eq]
  · simp only [Pi.smul_apply, smul_eq_mul, mul_pow, integral_const_mul]
    change a ^ 2 * mass b = 1
    unfold a
    rw [inv_pow, Real.sq_sqrt hm.le, inv_mul_cancel₀ hm.ne']

/-- Smooth unit-mass packets with support shrinking to the origin. -/
theorem bumps (d : ℕ) :
    ∃ (r : ℕ → ℝ) (V : ℕ → Euc d → ℝ), (∀ n, 0 < r n) ∧ Tendsto r atTop (𝓝 0) ∧
      (∀ n, V n ∈ testFunctions univ) ∧ (∀ n, tsupport (V n) ⊆ closedBall 0 (r n)) ∧
      ∀ n, (∫ x, V n x ^ 2) = 1 := by
  let r := fun n : ℕ => 1 / ((n : ℝ) + 1)
  have hr (n) : 0 < r n := by unfold r; positivity
  choose V hv hs hn using fun n => normalized_bump d (hr n)
  exact ⟨r, V, hr, tendsto_one_div_add_atTop_nhds_zero_nat, hv, hs, hn⟩

/-- Integrating in the center first separates the packet mass from the data. -/
private theorem spatial_integrable {d : ℕ} {v h : Euc d → ℝ}
    (hv : v ∈ testFunctions univ) (hi : Integrable h) :
    Integrable (fun p : Euc d × Euc d => v (p.1 - p.2) ^ 2 * h p.1)
      (volume.prod volume) := by
  have hv₂ : Integrable (fun x => v x ^ 2) :=
    (show Continuous (fun x => v x ^ 2) from hv.1.continuous.pow 2).integrable_of_hasCompactSupport
      (hv.2.1.comp_left (g := fun t : ℝ => t ^ 2) (by simp))
  rw [integrable_prod_iff]
  · refine ⟨.of_forall fun x => (hv₂.comp_sub_left x).mul_const (h x), ?_⟩
    simp only [norm_mul, Real.norm_of_nonneg (sq_nonneg _), integral_mul_const,
      integral_sub_left_eq_self (fun x => v x ^ 2)]
    exact hi.norm.const_mul _
  · have hc : Continuous (fun p : Euc d × Euc d => v (p.1 - p.2) ^ 2) :=
      (hv.1.continuous.comp (continuous_fst.sub continuous_snd)).pow 2
    exact hc.aestronglyMeasurable.mul
      (hi.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)

/-- The packet average is measurable even for merely integrable data. -/
theorem spatial_aestronglyMeasurable {d : ℕ} {v h : Euc d → ℝ}
    (hv : v ∈ testFunctions univ) (hi : Integrable h) :
    AEStronglyMeasurable (fun c => ∫ x, v (x - c) ^ 2 * h x) volume :=
  (spatial_integrable hv hi).integral_prod_right.aestronglyMeasurable

/-- Averaging against the translated squared packets costs at most the
Lipschitz constant times the packet radius times the L¹ norm of the data. -/
theorem spatial_error {d : ℕ} {v : Euc d → ℝ} {r K B R : ℝ}
    (hv : v ∈ testFunctions univ) (hs : tsupport v ⊆ closedBall 0 r)
    (hn : (∫ x, v x ^ 2) = 1) (hr : 0 < r)
    {h ψ : Euc d → ℝ} (hi : Integrable h) (hb : ∀ᵐ x, |h x| ≤ B)
    (hc : Continuous ψ) (hk : ∀ x y, |ψ x - ψ y| ≤ K * dist x y)
    (hp : tsupport ψ ⊆ closedBall 0 R) (hK : 0 ≤ K) :
    |(∫ x, ψ x * h x) - ∫ c, ψ c * ∫ x, v (x - c) ^ 2 * h x| ≤
      K * r * (∫ x, |h x|) := by
  have hψ : HasCompactSupport ψ :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hp
  obtain ⟨C, hC⟩ := hψ.exists_bound_of_continuous hc
  have hψh : Integrable (fun x => ψ x * h x) :=
    (hc.integrable_of_hasCompactSupport hψ).mul_bdd (c := B) hi.aestronglyMeasurable
      (by simpa only [Real.norm_eq_abs] using hb)
  let F := fun p : Euc d × Euc d => v (p.1 - p.2) ^ 2 * h p.1
  let G := fun p : Euc d × Euc d => v (p.1 - p.2) ^ 2 * (ψ p.1 * h p.1)
  let H := fun p : Euc d × Euc d => ψ p.2 * F p
  have hF : Integrable F (volume.prod volume) := spatial_integrable hv hi
  have hG : Integrable G (volume.prod volume) := spatial_integrable hv hψh
  have hH : Integrable H (volume.prod volume) :=
    hF.bdd_mul (hc.comp continuous_snd).aestronglyMeasurable (.of_forall fun p => hC p.2)
  have mass_eq (x : Euc d) : (∫ c, v (x - c) ^ 2) = 1 :=
    (integral_sub_left_eq_self (fun y => v y ^ 2) volume x).trans hn
  have h₁ : (∫ p, G p ∂volume.prod volume) = ∫ x, ψ x * h x := by
    rw [integral_prod G hG]
    simp only [G, integral_mul_const, mass_eq, one_mul]
  have h₂ : (∫ p, H p ∂volume.prod volume) = ∫ c, ψ c * ∫ x, v (x - c) ^ 2 * h x := by
    rw [integral_prod_symm H hH]
    simp only [H, F, integral_const_mul]
  have h₃ : (∫ p, |F p| ∂volume.prod volume) = ∫ x, |h x| := by
    rw [integral_prod _ hF.abs]
    simp only [F, abs_mul, abs_pow, sq_abs, integral_mul_const, mass_eq, one_mul]
  rw [← h₁, ← h₂, ← integral_sub hG hH, ← h₃, ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hF.abs.const_mul (K * r)) (.of_forall ?_)
  rintro ⟨x, c⟩
  change ‖v (x - c) ^ 2 * (ψ x * h x) - ψ c * F (x, c)‖ ≤ K * r * |F (x, c)|
  rw [mul_left_comm _ (ψ x)]
  change ‖ψ x * F (x, c) - ψ c * F (x, c)‖ ≤ _
  rw [← sub_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  by_cases ht : x - c ∈ tsupport v
  · have hd := mem_closedBall.mp (hs ht)
    rw [dist_zero_right, ← dist_eq_norm] at hd
    exact mul_le_mul_of_nonneg_right ((hk x c).trans (mul_le_mul_of_nonneg_left hd hK))
      (abs_nonneg _)
  · exact le_trans (le_of_eq (by simp [F, image_eq_zero_of_notMem_tsupport ht]))
      (mul_nonneg (mul_nonneg hK hr.le) (abs_nonneg _))

end Stacks.Packets
