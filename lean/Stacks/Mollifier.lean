-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.EdgeTail

@[expose] public noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped FourierTransform

namespace Stacks.Edges

private theorem centered_of_even {f : ℝ → ℝ} (he : Function.Even f) :
    (∫ x, x * f x) = 0 := by
  have h := integral_neg_eq_self (fun x : ℝ => x * f x) (μ := volume)
  simp only [he _, neg_mul, integral_neg] at h
  linarith

private theorem right_moment_pos {f : ℝ → ℝ} (hc : Continuous f)
    (hn : ∀ x, 0 ≤ f x) (h₀ : 0 < f 0) (hi : Integrable (fun x => x * f x)) :
    0 < ∫ x in Ici (0 : ℝ), x * f x := by
  have hnear : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < f x :=
    (hc.continuousWithinAt).eventually (lt_mem_nhds h₀)
  have hpos : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x := self_mem_nhdsWithin
  obtain ⟨x, hx, hfx⟩ := (hpos.and hnear).exists
  rw [← integral_indicator measurableSet_Ici]
  have eq : (Ici (0 : ℝ)).indicator (fun x => x * f x) = fun x => max x 0 * f x := by
    funext y
    by_cases hy : 0 ≤ y
    · rw [indicator_of_mem (mem_Ici.mpr hy), max_eq_left hy]
    · rw [indicator_of_notMem (mt mem_Ici.mp hy), max_eq_right (le_of_not_ge hy), zero_mul]
  have hint := hi.indicator (s := Ici (0 : ℝ)) measurableSet_Ici
  rw [eq] at hint ⊢
  apply integral_pos_of_integrable_nonneg_ne_zero (x := x)
    ((continuous_id.max continuous_const).mul hc) hint
    (fun y => mul_nonneg (le_max_right _ _) (hn _))
  exact (mul_pos (lt_max_of_lt_left hx) hfx).ne'

private theorem all_moments (g : SchwartzMap ℝ ℂ) (n : ℕ) :
    Integrable (fun x : ℝ => (1 + |x|)^n * ‖g x‖) := by
  simp_rw [add_pow, Finset.sum_mul, one_pow, one_mul, mul_right_comm _ (_ : ℝ) ‖g _‖]
  refine integrable_finsetSum _ fun m _ => ?_
  simpa only [Real.norm_eq_abs] using
    (g.integrable_pow_mul volume (n-m)).mul_const (n.choose m : ℝ)

open scoped ComplexConjugate

private theorem fourier_bump (b : ContDiffBump (0 : ℝ)) (x : ℝ) :
    𝓕 (fun y => (b y : ℂ)) (-x) = 𝓕 (fun y => (b y : ℂ)) x := by
  rw [← Real.fourierInv_eq_fourier_neg, Real.fourierInv_eq_fourier_comp_neg]
  simp only [b.neg]

private theorem conj_fourier_bump (b : ContDiffBump (0 : ℝ)) (x : ℝ) :
    conj (𝓕 (fun y => (b y : ℂ)) x) = 𝓕 (fun y => (b y : ℂ)) x := by
  refine Eq.trans ?_ (fourier_bump b x)
  rw [Real.fourier_eq', Real.fourier_eq', ← integral_conj]
  apply integral_congr_ae
  refine ae_of_all _ fun y => ?_
  simp [smul_eq_mul, ← Complex.exp_conj, map_ofNat]

private def bumpMap (b : ContDiffBump (0 : ℝ)) : SchwartzMap ℝ ℂ :=
  (b.hasCompactSupport.comp_left (g := Complex.ofReal) Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp b.contDiff)

/-- The bump is even and real, so its autocorrelation is its self-convolution. -/
private def correlation (b : ContDiffBump (0 : ℝ)) : SchwartzMap ℝ ℂ :=
  SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) (bumpMap b) (bumpMap b)

private theorem correlation_zero (b : ContDiffBump (0 : ℝ)) (t : ℝ)
    (ht : 2 * b.rOut < |t|) : correlation b t = 0 := by
  rw [correlation, SchwartzMap.convolution_apply, convolution_def]
  change (∫ x, (b x : ℂ) * (b (t - x) : ℂ)) = 0
  have hb (y : ℝ) (hy : b.rOut ≤ |y|) : b y = 0 :=
    b.zero_of_le_dist (by rwa [Real.dist_eq, sub_zero])
  have hz (x : ℝ) : (b x : ℂ) * (b (t - x) : ℂ) = 0 := by
    by_cases hx : b.rOut ≤ |x|
    · simp [hb x hx]
    have htx : b.rOut ≤ |t - x| := by
      have h := abs_add_le (t - x) x
      rw [sub_add_cancel] at h
      linarith
    simp [hb _ htx]
  simp_rw [hz]
  exact integral_zero _ _

private theorem inverse_correlation (b : ContDiffBump (0 : ℝ)) (x : ℝ) :
    (𝓕⁻ (correlation b)) x = (↑(‖𝓕 (fun y => (b y : ℂ)) x‖ ^ 2) : ℂ) := by
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg,
    ← SchwartzMap.fourier_coe, correlation, SchwartzMap.fourier_convolution,
    SchwartzMap.pairing_apply_apply, SchwartzMap.fourier_coe]
  change 𝓕 (fun y => (b y : ℂ)) (-x) * 𝓕 (fun y => (b y : ℂ)) (-x) = _
  rw [fourier_bump b, Complex.sq_norm, ← Complex.mul_conj, conj_fourier_bump]

private theorem inverse_norm (b : ContDiffBump (0 : ℝ)) (x : ℝ) :
    ‖(𝓕⁻ (correlation b)) x‖ = ‖𝓕 (fun y => (b y : ℂ)) x‖ ^ 2 := by
  rw [inverse_correlation, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]

private theorem inverse_pos (b : ContDiffBump (0 : ℝ)) :
    0 < ‖(𝓕⁻ (correlation b)) 0‖ := by
  have h : 𝓕 (fun y => (b y : ℂ)) 0 = (↑(∫ y, b y) : ℂ) := by
    simp [Real.fourier_eq', integral_complex_ofReal]
  rw [inverse_norm, h, Complex.norm_real, Real.norm_of_nonneg b.integral_pos.le]
  exact pow_pos b.integral_pos _

private theorem inverse_scaled (b : ContDiffBump (0 : ℝ)) (c t : ℝ) :
    𝓕 (fun x : ℝ => (↑(c * ‖(𝓕⁻ (correlation b)) x‖) : ℂ)) t =
      (c : ℂ) * correlation b t := by
  let g : SchwartzMap ℝ ℂ := 𝓕⁻ (correlation b)
  have he : (fun x : ℝ => (↑(c * ‖g x‖) : ℂ)) = ⇑((c : ℂ) • g) := by
    funext x
    rw [smul_apply, smul_eq_mul, Complex.ofReal_mul]
    unfold g
    rw [inverse_norm, inverse_correlation]
  rw [he, ← SchwartzMap.fourier_coe, FourierTransform.fourier_smul,
    FourierTransform.fourier_fourierInv_eq, smul_apply, smul_eq_mul]

/-- An even, nonnegative probability kernel with all absolute moments and bounded
Fourier support. Its density is the normalized squared modulus of a transformed bump. -/
theorem mollifier : ∃ (K : Kernel) (R : ℝ), 0 < R ∧ Continuous K.ρ ∧ Function.Even K.ρ ∧
    (∀ n : ℕ, Integrable (fun t => (1+|t|)^n * K.ρ t)) ∧
    ∀ t : ℝ, R < |t| → 𝓕 (fun x : ℝ => (K.ρ x : ℂ)) t = 0 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  let g : SchwartzMap ℝ ℂ := 𝓕⁻ (correlation b)
  have h₀ : 0 < ‖g 0‖ := inverse_pos b
  have hm : 0 < ∫ x, ‖g x‖ :=
    integral_pos_of_integrable_nonneg_ne_zero g.continuous.norm g.integrable.norm
      (fun _ => norm_nonneg _) h₀.ne'
  let c := (∫ x, ‖g x‖)⁻¹
  have hc : 0 < c := inv_pos.mpr hm
  let ρ : ℝ → ℝ := fun x => c * ‖g x‖
  have hcont : Continuous ρ := continuous_const.mul g.continuous.norm
  have hn (x : ℝ) : 0 ≤ ρ x := mul_nonneg hc.le (norm_nonneg _)
  have he : Function.Even ρ := by
    intro x
    unfold ρ g
    rw [inverse_norm, inverse_norm, fourier_bump]
  have hw : Integrable (fun x => x * ρ x) := by
    apply (integrable_norm_iff (continuous_id.mul hcont).aestronglyMeasurable).mp
    simp only [Pi.mul_apply, id_eq, norm_mul, Real.norm_of_nonneg (hn _)]
    simp only [ρ, mul_left_comm _ c]
    simpa only [pow_one] using (g.integrable_pow_mul volume 1).const_mul c
  have hmass : (∫ x, ρ x) = 1 := by
    unfold ρ
    rw [integral_const_mul]
    exact inv_mul_cancel₀ hm.ne'
  let K : Kernel := ⟨ρ, hn, g.integrable.norm.const_mul c, hmass, hw,
    centered_of_even he, right_moment_pos hcont hn (mul_pos hc h₀) hw⟩
  refine ⟨K, 2 * b.rOut, mul_pos (by norm_num) b.rOut_pos, hcont, he, ?_, ?_⟩
  · intro n
    change Integrable (fun x => (1 + |x|)^n * (c * ‖g x‖))
    simp_rw [mul_left_comm _ c]
    exact (all_moments g n).const_mul c
  · intro t ht
    exact (inverse_scaled b c t).trans (by rw [correlation_zero b t ht, mul_zero])

end Stacks.Edges
