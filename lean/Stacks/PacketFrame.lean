-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.ModeTrace
public import Stacks.PacketCos

@[expose] public noncomputable section
open Drum MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace FourierTransform ENNReal

namespace Stacks.Packets

variable {d : ℕ} {D : Set (Euc d)} {k : ℝ}

variable (S : Patch.Spectrum D k)

def intensity (v : Euc d → ℝ) (p : Euc d) (j : ℕ) :=
  project S (pulse v p 0) j ^ 2 + project S (pulse v p (π / 2)) j ^ 2

variable {v : Euc d → ℝ}

theorem intensity_nonneg (v : Euc d → ℝ) (p : Euc d) (j : ℕ) :
    0 ≤ intensity S v p j :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- With Mathlib's Fourier sign, the shift by π/2 gives the imaginary part. -/
theorem intensity_eq_norm_sq_fourier_of_integrable (p : Euc d) (j : ℕ)
    (hi : Integrable (fun x => v x * S.φ j x)) :
    intensity S v p j = ‖𝓕 (fun x => ((v x * S.φ j x : ℝ) : ℂ)) p‖ ^ 2 := by
  let g := fun x => ((v x * S.φ j x : ℝ) : ℂ)
  have hk : Integrable (fun x => Real.fourierChar (-⟪x, p⟫) • g x) :=
    (Real.fourierIntegral_convergent_iff p).mpr hi.ofReal
  have hr : (𝓕 g p).re = project S (pulse v p 0) j := by
    unfold project l2Inner
    refine (integral_re hk).symm.trans (integral_congr_ae (.of_forall fun x => ?_))
    change (Real.fourierChar (-⟪x, p⟫) • g x).re = _
    simp only [g, pulse, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.exp_ofReal_mul_I_re, mul_neg, Real.cos_neg, add_zero]
    rw [real_inner_comm x p]
    ring
  have him : (𝓕 g p).im = project S (pulse v p (π / 2)) j := by
    unfold project l2Inner
    refine (integral_im hk).symm.trans (integral_congr_ae (.of_forall fun x => ?_))
    change (Real.fourierChar (-⟪x, p⟫) • g x).im = _
    simp only [g, pulse, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
      Complex.exp_ofReal_mul_I_im, mul_neg, Real.sin_neg, Real.cos_add_pi_div_two]
    rw [real_inner_comm x p]
    ring
  change intensity S v p j = ‖𝓕 g p‖ ^ 2
  rw [Complex.sq_norm, Complex.normSq_apply, hr, him, intensity, sq, sq]

theorem intensity_eq_norm_sq_fourier (hv : v ∈ testFunctions univ) (p : Euc d) (j : ℕ) :
    intensity S v p j = ‖𝓕 (fun x => ((v x * S.φ j x : ℝ) : ℂ)) p‖ ^ 2 := by
  have hv₂ : MemLp v 2 := hv.1.continuous.memLp_of_hasCompactSupport hv.2.1
  exact intensity_eq_norm_sq_fourier_of_integrable S p j (hv₂.integrable_mul (S.basis.rep j).lp)

/-- Plancherel for one mode. The unit mass of each basis vector makes the
bound on the integral independent of the mode index. -/
theorem intensity_plancherel_of_bounded (hc : Continuous v) {C : ℝ}
    (hC : ∀ x, ‖v x‖ ≤ C) (j : ℕ) :
    Integrable (fun p => intensity S v p j) ∧
    (∫ p, intensity S v p j) = S.atom v j ∧ S.atom v j ≤ C ^ 2 := by
  have hi : Integrable (fun x => v x * S.φ j x) :=
    (LocalCount.mode_integrable S j).bdd_mul hc.aestronglyMeasurable (.of_forall hC)
  have hb (x) : v x ^ 2 ≤ C ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (norm_nonneg _) (hC x) 2
  have hφ := (S.basis.rep j).lp.integrable_sq
  have hs : Integrable (fun x => v x ^ 2 * S.φ j x ^ 2) := by
    apply hφ.bdd_mul (c := C ^ 2) (hc.pow 2).aestronglyMeasurable
    exact .of_forall fun x => by
      rw [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _)]
      exact hb x
  let g := fun x => ((v x * S.φ j x : ℝ) : ℂ)
  have hg : Integrable g := hi.ofReal
  have he (x) : ‖g x‖ ^ 2 = v x ^ 2 * S.φ j x ^ 2 := by
    simp only [g, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
  have h₂ : MemLp g 2 := by
    rw [memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable]
    simp_rw [he]
    exact hs
  have hp := plancherel_core hg h₂
  simp_rw [he] at hp
  simp_rw [fun p => intensity_eq_norm_sq_fourier_of_integrable S p j hi]
  refine ⟨hp.1, hp.2, ?_⟩
  have hu : (∫ x, S.φ j x ^ 2) = 1 := (S.basis.rep j).mass_eq.trans (S.basis.unit j)
  refine (integral_mono hs (hφ.const_mul (C ^ 2))
    (fun x => mul_le_mul_of_nonneg_right (hb x) (sq_nonneg _))).trans_eq ?_
  rw [integral_const_mul, hu, mul_one]

theorem intensity_integrable (hv : v ∈ testFunctions univ) (j : ℕ) :
    Integrable (fun p => intensity S v p j) := by
  obtain ⟨C, hC⟩ := hv.2.1.exists_bound_of_continuous hv.1.continuous
  exact (intensity_plancherel_of_bounded S hv.1.continuous hC j).1

theorem integral_intensity (hv : v ∈ testFunctions univ) (j : ℕ) :
    (∫ p, intensity S v p j) = S.atom v j := by
  obtain ⟨C, hC⟩ := hv.2.1.exists_bound_of_continuous hv.1.continuous
  exact (intensity_plancherel_of_bounded S hv.1.continuous hC j).2.1

private theorem integrable_series {F : ℕ → Euc d → ℝ}
    (hi : ∀ j, Integrable (F j)) (hs : Summable (fun j => ∫ p, ‖F j p‖)) :
    Integrable (fun p => ∑' j, F j p) := by
  refine ⟨.tsum (fun j => (hi j).aestronglyMeasurable), ?_⟩
  have hm (j) : AEMeasurable (fun p => ‖F j p‖ₑ) volume := (hi j).aestronglyMeasurable.eNorm
  have ht : (∫⁻ p, ∑' j, ‖F j p‖ₑ) < ⊤ := by
    rw [lintegral_tsum hm]
    simp_rw [← fun j => ofReal_integral_norm_eq_lintegral_eNorm (hi j)]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => integral_nonneg fun p => norm_nonneg _) hs]
    exact ENNReal.ofReal_lt_top
  refine lt_of_le_of_lt ?_ ht
  exact lintegral_mono fun p => eNorm_tsum_le_tsum_eNorm

/-- Fubini for the plane wave frame with a bounded continuous envelope.
The sum of the integral norms is bounded by C² times the sum of |f|. -/
theorem frame_of_bounded (hc : Continuous v) {C : ℝ} (hC : ∀ x, ‖v x‖ ≤ C)
    {f : ℕ → ℝ} (hf : Summable f) :
    Integrable (fun p => ∑' j, f j * intensity S v p j) ∧
    (∫ p, ∑' j, f j * intensity S v p j) = ∑' j, f j * S.atom v j := by
  let F := fun j p => f j * intensity S v p j
  have hp := intensity_plancherel_of_bounded S hc hC
  have hi (j) : Integrable (F j) := (hp j).1.const_mul _
  have hm (j) : (∫ p, intensity S v p j) = S.atom v j := (hp j).2.1
  have hs : Summable (fun j => ∫ p, ‖F j p‖) := by
    simp_rw [F, Real.norm_eq_abs, abs_mul, abs_of_nonneg (intensity_nonneg S v _ _),
      integral_const_mul, hm]
    exact Summable.of_nonneg_of_le (fun j => mul_nonneg (abs_nonneg _) (S.atom_pos v j))
      (fun j => mul_le_mul_of_nonneg_left (hp j).2.2 (abs_nonneg _)) (hf.abs.mul_right (C ^ 2))
  refine ⟨integrable_series hi hs,
    (integral_tsum_of_summable_integral_norm hi hs).symm.trans (tsum_congr fun j => ?_)⟩
  simp only [F, integral_const_mul, hm]

theorem frame (hv : v ∈ testFunctions univ) {f : ℕ → ℝ} (hf : Summable f) :
    Integrable (fun p => ∑' j, f j * intensity S v p j) ∧
    (∫ p, ∑' j, f j * intensity S v p j) = ∑' j, f j * S.atom v j := by
  obtain ⟨C, hC⟩ := hv.2.1.exists_bound_of_continuous hv.1.continuous
  exact frame_of_bounded S hv.1.continuous hC hf

end Stacks.Packets
