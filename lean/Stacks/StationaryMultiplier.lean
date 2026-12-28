-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core

@[expose] public section

open MeasureTheory Set Filter Drum FourierTransform
open scoped ENNReal ContDiff BigOperators InnerProductSpace

noncomputable section

namespace Stacks.Stationary

/-! ## 1. Hemisphere Fourier symbol and uniform continuity bounds -/

/-- The hemisphere Fourier multiplier symbol `m_a(ξ) = (a² - |ξ|²)_+^{1/2}` on `ℝ^n`. -/
def hemisphereSymbol {n : ℕ} (a : ℝ) (ξ : Euc n) : ℝ :=
  Real.sqrt (max (a ^ 2 - ‖ξ‖ ^ 2) 0)

theorem hemisphereSymbol_nonneg {n : ℕ} (a : ℝ) (ξ : Euc n) :
    0 ≤ hemisphereSymbol a ξ :=
  Real.sqrt_nonneg _

@[simp]
theorem hemisphereSymbol_zero {n : ℕ} (ξ : Euc n) :
    hemisphereSymbol 0 ξ = 0 := by
  have h : max ((0 : ℝ) ^ 2 - ‖ξ‖ ^ 2) 0 = 0 :=
    max_eq_right (by nlinarith [sq_nonneg ‖ξ‖])
  rw [hemisphereSymbol, h, Real.sqrt_zero]

@[simp]
theorem hemisphereSymbol_neg_param {n : ℕ} (a : ℝ) (ξ : Euc n) :
    hemisphereSymbol (-a) ξ = hemisphereSymbol a ξ := by
  simp [hemisphereSymbol]

@[simp]
theorem hemisphereSymbol_neg_freq {n : ℕ} (a : ℝ) (ξ : Euc n) :
    hemisphereSymbol a (-ξ) = hemisphereSymbol a ξ := by
  simp [hemisphereSymbol]

theorem hemisphereSymbol_eq_zero_of_le_norm {n : ℕ} {a : ℝ} {ξ : Euc n}
    (ha : 0 ≤ a) (hξ : a ≤ ‖ξ‖) :
    hemisphereSymbol a ξ = 0 := by
  have hle : a ^ 2 - ‖ξ‖ ^ 2 ≤ 0 := by nlinarith
  rw [hemisphereSymbol, max_eq_right hle, Real.sqrt_zero]

theorem hemisphereSymbol_sq_of_norm_le {n : ℕ} {a : ℝ} {ξ : Euc n}
    (hξ : ‖ξ‖ ≤ a) :
    (hemisphereSymbol a ξ) ^ 2 = a ^ 2 - ‖ξ‖ ^ 2 := by
  have h0 : 0 ≤ ‖ξ‖ := norm_nonneg ξ
  have hge : 0 ≤ a ^ 2 - ‖ξ‖ ^ 2 := by nlinarith
  rw [hemisphereSymbol, max_eq_left hge, Real.sq_sqrt hge]

theorem hemisphereSymbol_sq {n : ℕ} (a : ℝ) (ξ : Euc n) :
    (hemisphereSymbol a ξ) ^ 2 = max (a ^ 2 - ‖ξ‖ ^ 2) 0 :=
  Real.sq_sqrt (le_max_right _ _)

theorem hemisphereSymbol_le_abs {n : ℕ} (a : ℝ) (ξ : Euc n) :
    hemisphereSymbol a ξ ≤ |a| := by
  rw [hemisphereSymbol, ← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  exact max_le (by nlinarith [sq_nonneg ‖ξ‖]) (sq_nonneg a)

theorem hemisphereSymbol_le {n : ℕ} {a : ℝ} (ha : 0 ≤ a) (ξ : Euc n) :
    hemisphereSymbol a ξ ≤ a := by
  simpa [abs_of_nonneg ha] using hemisphereSymbol_le_abs a ξ

theorem continuous_hemisphereSymbol {n : ℕ} (a : ℝ) :
    Continuous (hemisphereSymbol a : Euc n → ℝ) := by
  unfold hemisphereSymbol
  fun_prop

/-- Algebraic cancellation `(‖ξ‖² - a²) + m_a(ξ)² = (‖ξ‖² - a²)_+` underlying Plancherel splitting. -/
theorem freq_excess_add_hemisphereSymbol_sq {n : ℕ} (a : ℝ) (ξ : Euc n) :
    (‖ξ‖ ^ 2 - a ^ 2) + (hemisphereSymbol a ξ) ^ 2 = max (‖ξ‖ ^ 2 - a ^ 2) 0 := by
  rw [hemisphereSymbol_sq]
  by_cases h : a ^ 2 ≤ ‖ξ‖ ^ 2
  · rw [max_eq_right (by linarith), max_eq_left (by linarith), add_zero]
  · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
    ring

/-- Elementary square-root Hölder inequality `|√x - √y| ≤ √|x - y|` for `x, y ≥ 0`. -/
theorem abs_sqrt_sub_sqrt_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.sqrt x - Real.sqrt y| ≤ Real.sqrt |x - y| := by
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  rcases le_total x y with hxy | hyx
  · have h1 : Real.sqrt x ≤ Real.sqrt y := Real.sqrt_le_sqrt hxy
    have h2 : (Real.sqrt y - Real.sqrt x) ^ 2 ≤
        (Real.sqrt y - Real.sqrt x) * (Real.sqrt y + Real.sqrt x) := by
      nlinarith [Real.sqrt_nonneg x, Real.sqrt_nonneg y]
    have h3 : (Real.sqrt y - Real.sqrt x) * (Real.sqrt y + Real.sqrt x) = y - x := by
      nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy]
    rw [abs_of_nonpos (by linarith)]
    linarith
  · have h1 : Real.sqrt y ≤ Real.sqrt x := Real.sqrt_le_sqrt hyx
    have h2 : (Real.sqrt x - Real.sqrt y) ^ 2 ≤
        (Real.sqrt x - Real.sqrt y) * (Real.sqrt x + Real.sqrt y) := by
      nlinarith [Real.sqrt_nonneg x, Real.sqrt_nonneg y]
    have h3 : (Real.sqrt x - Real.sqrt y) * (Real.sqrt x + Real.sqrt y) = x - y := by
      nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy]
    rw [abs_of_nonneg (by linarith)]
    linarith

/-- Uniform symbol continuity bound `‖m_a - m_b‖_∞ ≤ |a² - b²|^{1/2}`. -/
theorem abs_hemisphereSymbol_sub_le {n : ℕ} (a b : ℝ) (ξ : Euc n) :
    |hemisphereSymbol a ξ - hemisphereSymbol b ξ| ≤ Real.sqrt |a ^ 2 - b ^ 2| := by
  unfold hemisphereSymbol
  refine (abs_sqrt_sub_sqrt_le (le_max_right _ _) (le_max_right _ _)).trans ?_
  apply Real.sqrt_le_sqrt
  have hmax : ∀ u v : ℝ, |max u 0 - max v 0| ≤ |u - v| := by
    intro u v
    by_cases hu : 0 ≤ u <;> by_cases hv : 0 ≤ v
    · simp [max_eq_left hu, max_eq_left hv]
    · simp only [max_eq_left hu, max_eq_right (le_of_not_ge hv), sub_zero]
      rw [abs_of_nonneg hu, abs_of_nonneg (by linarith)]
      linarith
    · simp only [max_eq_right (le_of_not_ge hu), max_eq_left hv, zero_sub, abs_neg]
      rw [abs_of_nonneg hv, abs_of_nonpos (by linarith)]
      linarith
    · simp [max_eq_right (le_of_not_ge hu), max_eq_right (le_of_not_ge hv)]
  have hsub : (a ^ 2 - ‖ξ‖ ^ 2) - (b ^ 2 - ‖ξ‖ ^ 2) = a ^ 2 - b ^ 2 := by ring
  rw [← hsub]
  exact hmax (a ^ 2 - ‖ξ‖ ^ 2) (b ^ 2 - ‖ξ‖ ^ 2)

/-! ## 2. Bounded measurable multiplication and Fourier multipliers on `L²(ℝ^n)` -/

/-- Complex `L²(ℝ^n)` space used for Plancherel and the Fourier multiplier `B_a`. -/
abbrev L2Euc (n : ℕ) : Type := Lp ℂ 2 (volume : Measure (Euc n))

/-- The unitary `L²` Fourier transform `Lp.fourierTransformₗᵢ` on `ℝ^n`. -/
abbrev fourierL2 (n : ℕ) : L2Euc n ≃ₗᵢ[ℂ] L2Euc n :=
  Lp.fourierTransformₗᵢ (Euc n) ℂ

theorem integrable_norm_sq_L2Euc {n : ℕ} (u : L2Euc n) :
    Integrable (fun x : Euc n => ‖(u : Euc n → ℂ) x‖ ^ 2) := by
  have hint := (L2.integrable_inner (𝕜 := ℂ) u u).re
  refine hint.congr (Filter.Eventually.of_forall fun x => ?_)
  exact (norm_sq_eq_re_inner (𝕜 := ℂ) ((u : Euc n → ℂ) x)).symm

theorem norm_sq_L2Euc {n : ℕ} (u : L2Euc n) :
    ‖u‖ ^ 2 = ∫ x : Euc n, ‖(u : Euc n → ℂ) x‖ ^ 2 := by
  have hre : ‖u‖ ^ 2 = RCLike.re ⟪u, u⟫_ℂ := norm_sq_eq_re_inner (𝕜 := ℂ) u
  rw [hre, L2.inner_def]
  have hint : Integrable (fun x : Euc n => ⟪(u : Euc n → ℂ) x, (u : Euc n → ℂ) x⟫_ℂ) :=
    L2.integrable_inner (𝕜 := ℂ) u u
  have hpull : Complex.re (∫ x : Euc n, ⟪(u : Euc n → ℂ) x, (u : Euc n → ℂ) x⟫_ℂ) =
      ∫ x : Euc n, Complex.re ⟪(u : Euc n → ℂ) x, (u : Euc n → ℂ) x⟫_ℂ :=
    (Complex.reCLM.integral_comp_comm hint).symm
  change Complex.re (∫ x : Euc n, ⟪(u : Euc n → ℂ) x, (u : Euc n → ℂ) x⟫_ℂ) = _
  rw [hpull]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  exact (norm_sq_eq_re_inner (𝕜 := ℂ) ((u : Euc n → ℂ) x)).symm

theorem memLp_bdd_mul_L2Euc {n : ℕ} {g : Euc n → ℂ} (hg : AEStronglyMeasurable g volume)
    {C : ℝ} (hbound : ∀ x : Euc n, ‖g x‖ ≤ C) (u : L2Euc n) :
    MemLp (fun x : Euc n => g x * (u : Euc n → ℂ) x) 2 volume := by
  refine ((Lp.memLp u).norm.const_mul C).mono' (hg.mul (Lp.aestronglyMeasurable u)) ?_
  filter_upwards with x
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hbound x) (norm_nonneg _)

/-- Continuous linear multiplication operator `u ↦ g · u` on `L²(ℝ^n)` for bounded measurable `g`. -/
def mulBoundedL2 {n : ℕ} (g : Euc n → ℂ) (hg : AEStronglyMeasurable g volume)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ x : Euc n, ‖g x‖ ≤ C) :
    L2Euc n →L[ℂ] L2Euc n :=
  LinearMap.mkContinuous
    { toFun := fun u => (memLp_bdd_mul_L2Euc hg hbound u).toLp _
      map_add' := fun u v => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_add u v] with x hx
        dsimp only [Pi.add_apply]
        rw [hx, Pi.add_apply, mul_add]
      map_smul' := fun c u => by
        simp only [RingHom.id_apply]
        rw [← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_smul c u] with x hx
        dsimp only [Pi.smul_apply]
        rw [hx, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm] }
    C
    (fun u => by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      set w : L2Euc n := (memLp_bdd_mul_L2Euc hg hbound u).toLp _
      have h0 : 0 ≤ ‖w‖ := norm_nonneg w
      have hC0 : 0 ≤ C * ‖u‖ := mul_nonneg hC (norm_nonneg u)
      rw [← abs_of_nonneg h0, ← abs_of_nonneg hC0, ← sq_le_sq]
      rw [norm_sq_L2Euc w, mul_pow, norm_sq_L2Euc u, ← integral_const_mul]
      have hcoe : (w : Euc n → ℂ) =ᵐ[volume] fun x => g x * (u : Euc n → ℂ) x :=
        (memLp_bdd_mul_L2Euc hg hbound u).coeFn_toLp
      refine integral_mono_ae (integrable_norm_sq_L2Euc w)
        ((integrable_norm_sq_L2Euc u).const_mul (C ^ 2)) ?_
      filter_upwards [hcoe] with x hx
      rw [hx, norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hbound x) 2) (sq_nonneg _))

theorem coeFn_mulBoundedL2 {n : ℕ} (g : Euc n → ℂ) (hg : AEStronglyMeasurable g volume)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ x : Euc n, ‖g x‖ ≤ C) (u : L2Euc n) :
    (mulBoundedL2 g hg C hC hbound u : Euc n → ℂ) =ᵐ[volume]
      fun x => g x * (u : Euc n → ℂ) x :=
  (memLp_bdd_mul_L2Euc hg hbound u).coeFn_toLp

theorem opNorm_mulBoundedL2_le {n : ℕ} (g : Euc n → ℂ) (hg : AEStronglyMeasurable g volume)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ x : Euc n, ‖g x‖ ≤ C) :
    ‖mulBoundedL2 g hg C hC hbound‖ ≤ C :=
  LinearMap.mkContinuous_norm_le _ hC _

/-- Rescaled complex symbol `η ↦ m_a(2π η)` matching the `e^{-2π i y · η}` Fourier convention on `L²(ℝ^n)`. -/
def rescaledHemisphere {n : ℕ} (a : ℝ) (η : Euc n) : ℂ :=
  (hemisphereSymbol a ((2 * Real.pi) • η) : ℂ)

theorem continuous_rescaledHemisphere {n : ℕ} (a : ℝ) :
    Continuous (rescaledHemisphere a : Euc n → ℂ) := by
  unfold rescaledHemisphere
  have hlin : Continuous (fun η : Euc n => (2 * Real.pi) • η) :=
    continuous_id.const_smul (2 * Real.pi)
  exact Complex.continuous_ofReal.comp ((continuous_hemisphereSymbol a).comp hlin)

theorem norm_rescaledHemisphere_le {n : ℕ} (a : ℝ) (η : Euc n) :
    ‖rescaledHemisphere a η‖ ≤ |a| := by
  rw [rescaledHemisphere, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (hemisphereSymbol_nonneg _ _)]
  exact hemisphereSymbol_le_abs a _

/-- The actual Fourier multiplier operator `B_a` on `L²(ℝ^n)` with phase-`e^{-i y·ξ}` symbol
`m_a(ξ) = (a² - |ξ|²)_+^{1/2}`. Under the change of frequency `ξ = 2π η`, multiplying `(2π)^{-n/2} 𝓕 v(ξ / 2π)`
by `m_a(ξ)` and inverting coincides identically with `𝓕⁻ (m_a(2π ·) 𝓕 v)`. -/
def ballFourierMultiplier (n : ℕ) (a : ℝ) : L2Euc n →L[ℂ] L2Euc n :=
  (fourierL2 n).symm.toLinearIsometry.toContinuousLinearMap ∘L
    mulBoundedL2 (rescaledHemisphere a) (continuous_rescaledHemisphere a).aestronglyMeasurable
      |a| (abs_nonneg a) (norm_rescaledHemisphere_le a) ∘L
    (fourierL2 n).toLinearIsometry.toContinuousLinearMap

theorem fourier_ballFourierMultiplier_eq {n : ℕ} (a : ℝ) (u : L2Euc n) :
    fourierL2 n (ballFourierMultiplier n a u) =
      mulBoundedL2 (rescaledHemisphere a) (continuous_rescaledHemisphere a).aestronglyMeasurable
        |a| (abs_nonneg a) (norm_rescaledHemisphere_le a) (fourierL2 n u) :=
  (fourierL2 n).apply_symm_apply _

theorem fourier_ballFourierMultiplier {n : ℕ} (a : ℝ) (u : L2Euc n) :
    (fourierL2 n (ballFourierMultiplier n a u) : Euc n → ℂ) =ᵐ[volume]
      fun η : Euc n => rescaledHemisphere a η * (fourierL2 n u : Euc n → ℂ) η := by
  rw [fourier_ballFourierMultiplier_eq]
  exact coeFn_mulBoundedL2 _ _ _ _ _ (fourierL2 n u)

@[simp]
theorem ballFourierMultiplier_zero (n : ℕ) :
    ballFourierMultiplier n 0 = 0 := by
  ext1 u
  apply (fourierL2 n).injective
  change fourierL2 n (ballFourierMultiplier n 0 u) = fourierL2 n 0
  rw [map_zero]
  apply Lp.ext_iff.mpr
  filter_upwards [fourier_ballFourierMultiplier (n := n) 0 u,
    Lp.coeFn_zero ℂ 2 (volume : Measure (Euc n))] with η h1 h2
  rw [h1, h2]
  simp [rescaledHemisphere]

theorem opNorm_ballFourierMultiplier_le {n : ℕ} {a : ℝ} (ha : 0 ≤ a) :
    ‖ballFourierMultiplier n a‖ ≤ a := by
  refine ContinuousLinearMap.opNorm_le_bound _ ha fun u => ?_
  rw [← (fourierL2 n).norm_map (ballFourierMultiplier n a u), ← (fourierL2 n).norm_map u,
    fourier_ballFourierMultiplier_eq]
  calc ‖mulBoundedL2 (rescaledHemisphere a) (continuous_rescaledHemisphere a).aestronglyMeasurable
        |a| (abs_nonneg a) (norm_rescaledHemisphere_le a) (fourierL2 n u)‖
      ≤ |a| * ‖fourierL2 n u‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (opNorm_mulBoundedL2_le _ _ _ _ _) (norm_nonneg _))
    _ = a * ‖fourierL2 n u‖ := by rw [abs_of_nonneg ha]

/-- Operator-norm continuity `‖B_a - B_b‖ ≤ |a² - b²|^{1/2}` on `L²(ℝ^n)`. -/
theorem opNorm_ballFourierMultiplier_sub_le (n : ℕ) (a b : ℝ) :
    ‖ballFourierMultiplier n a - ballFourierMultiplier n b‖ ≤ Real.sqrt |a ^ 2 - b ^ 2| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun u => ?_
  set diff : L2Euc n := ballFourierMultiplier n a u - ballFourierMultiplier n b u
  change ‖diff‖ ≤ Real.sqrt |a ^ 2 - b ^ 2| * ‖u‖
  rw [← (fourierL2 n).norm_map diff, ← (fourierL2 n).norm_map u]
  have h0 : 0 ≤ ‖fourierL2 n diff‖ := norm_nonneg _
  have h1 : 0 ≤ Real.sqrt |a ^ 2 - b ^ 2| * ‖fourierL2 n u‖ :=
    mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  rw [← abs_of_nonneg h0, ← abs_of_nonneg h1, ← sq_le_sq]
  rw [norm_sq_L2Euc (fourierL2 n diff), mul_pow, Real.sq_sqrt (abs_nonneg _),
    norm_sq_L2Euc (fourierL2 n u), ← integral_const_mul]
  have hf_sub : (fourierL2 n diff : Euc n → ℂ) =ᵐ[volume]
      fun η : Euc n =>
        (rescaledHemisphere a η - rescaledHemisphere b η) * (fourierL2 n u : Euc n → ℂ) η := by
    have hmap : fourierL2 n diff =
        fourierL2 n (ballFourierMultiplier n a u) - fourierL2 n (ballFourierMultiplier n b u) :=
      map_sub (fourierL2 n) _ _
    rw [hmap]
    filter_upwards [
      Lp.coeFn_sub (fourierL2 n (ballFourierMultiplier n a u))
        (fourierL2 n (ballFourierMultiplier n b u)),
      fourier_ballFourierMultiplier a u,
      fourier_ballFourierMultiplier b u] with η hsub ha hb
    rw [hsub, Pi.sub_apply, ha, hb, sub_mul]
  refine integral_mono_ae (integrable_norm_sq_L2Euc (fourierL2 n diff))
    ((integrable_norm_sq_L2Euc (fourierL2 n u)).const_mul |a ^ 2 - b ^ 2|) ?_
  filter_upwards [hf_sub] with η hη
  rw [hη, norm_mul, mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have hsym : ‖rescaledHemisphere a η - rescaledHemisphere b η‖ ≤ Real.sqrt |a ^ 2 - b ^ 2| := by
    rw [rescaledHemisphere, rescaledHemisphere, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
    exact abs_hemisphereSymbol_sub_le a b ((2 * Real.pi) • η)
  calc ‖rescaledHemisphere a η - rescaledHemisphere b η‖ ^ 2
      ≤ (Real.sqrt |a ^ 2 - b ^ 2|) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hsym 2
    _ = |a ^ 2 - b ^ 2| := Real.sq_sqrt (abs_nonneg _)

/-- Self-adjointness of `B_a` on `L²(ℝ^n)`: `⟪B_a u, w⟫ = ⟪u, B_a w⟫`. -/
theorem inner_ballFourierMultiplier {n : ℕ} (a : ℝ) (u w : L2Euc n) :
    ⟪ballFourierMultiplier n a u, w⟫_ℂ = ⟪u, ballFourierMultiplier n a w⟫_ℂ := by
  rw [← (fourierL2 n).inner_map_map (ballFourierMultiplier n a u) w,
    ← (fourierL2 n).inner_map_map u (ballFourierMultiplier n a w)]
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [fourier_ballFourierMultiplier a u, fourier_ballFourierMultiplier a w] with η hu hw
  rw [hu, hw]
  simp only [rescaledHemisphere, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

/-! ## 3. Unitary Fourier transform with phase `e^{-i y · ξ}` and the ball multiplier energy -/

/-- Pointwise unitary Fourier transform `(2π)^{-n/2} ∫ e^{-i ⟪y, ξ⟫} v(y) dy` with phase `e^{-i y · ξ}`. -/
def unitaryFourier {n : ℕ} (v : Euc n → ℂ) (ξ : Euc n) : ℂ :=
  (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
    ∫ y : Euc n, Complex.exp (-Complex.I * (⟪y, ξ⟫_ℝ : ℂ)) * v y

/-- Relation between the phase-`e^{-i y · ξ}` unitary Fourier transform and Mathlib's `𝓕`. -/
theorem unitaryFourier_two_pi_smul {n : ℕ} (v : Euc n → ℂ) (η : Euc n) :
    unitaryFourier v ((2 * Real.pi) • η) =
      (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) * 𝓕 v η := by
  rw [unitaryFourier, Real.fourier_eq]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  dsimp only
  rw [Circle.smul_def, Real.fourierChar_apply, inner_smul_right]
  congr 1
  congr 1
  push_cast
  ring

/-- Every smooth compactly supported real test function `v ∈ Drum.testFunctions S` lies in `L²(ℝ^n)`. -/
theorem memLp_of_mem_testFunctions {n : ℕ} {S : Set (Euc n)} {v : Euc n → ℝ}
    (hv : v ∈ Drum.testFunctions S) :
    MemLp (fun y : Euc n => (v y : ℂ)) 2 (volume : Measure (Euc n)) :=
  (Complex.continuous_ofReal.comp hv.1.continuous).memLp_of_hasCompactSupport
    (hv.2.1.comp_left Complex.ofReal_zero)

/-- Spatial restriction projection `u ↦ 𝟏_S u` on `L²(ℝ^n)`. -/
def indicatorL2 {n : ℕ} (S : Set (Euc n)) (hS : MeasurableSet S) : L2Euc n →L[ℂ] L2Euc n :=
  mulBoundedL2 (S.indicator fun _ => (1 : ℂ))
    (aestronglyMeasurable_const.indicator hS)
    1 zero_le_one
    (fun x => by
      by_cases hx : x ∈ S <;> simp [hx])

theorem coeFn_indicatorL2 {n : ℕ} (S : Set (Euc n)) (hS : MeasurableSet S) (u : L2Euc n) :
    (indicatorL2 S hS u : Euc n → ℂ) =ᵐ[volume]
      fun y => S.indicator (fun _ => (1 : ℂ)) y * (u : Euc n → ℂ) y :=
  coeFn_mulBoundedL2 _ _ _ _ _ u

@[simp]
theorem indicatorL2_idem {n : ℕ} (S : Set (Euc n)) (hS : MeasurableSet S) (u : L2Euc n) :
    indicatorL2 S hS (indicatorL2 S hS u) = indicatorL2 S hS u := by
  apply Lp.ext_iff.mpr
  filter_upwards [coeFn_indicatorL2 S hS (indicatorL2 S hS u),
    coeFn_indicatorL2 S hS u] with y h1 h2
  rw [h1, h2]
  by_cases hy : y ∈ S <;> simp [hy]

theorem inner_indicatorL2 {n : ℕ} (S : Set (Euc n)) (hS : MeasurableSet S) (u w : L2Euc n) :
    ⟪indicatorL2 S hS u, w⟫_ℂ = ⟪u, indicatorL2 S hS w⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_indicatorL2 S hS u, coeFn_indicatorL2 S hS w] with y hu hw
  rw [hu, hw]
  by_cases hy : y ∈ S <;> simp [hy]

theorem norm_sq_indicatorL2 {n : ℕ} (S : Set (Euc n)) (hS : MeasurableSet S) (u : L2Euc n) :
    ‖indicatorL2 S hS u‖ ^ 2 = ∫ y in S, ‖(u : Euc n → ℂ) y‖ ^ 2 := by
  rw [norm_sq_L2Euc, ← integral_indicator hS]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_indicatorL2 S hS u] with y hy
  rw [hy]
  by_cases hys : y ∈ S <;> simp [hys]

theorem norm_sq_indicatorL2_add_compl {n : ℕ} (S : Set (Euc n)) (hS : MeasurableSet S) (u : L2Euc n) :
    ‖indicatorL2 S hS u‖ ^ 2 + ‖indicatorL2 Sᶜ hS.compl u‖ ^ 2 = ‖u‖ ^ 2 := by
  rw [norm_sq_indicatorL2, norm_sq_indicatorL2, norm_sq_L2Euc]
  exact integral_add_compl hS (integrable_norm_sq_L2Euc u)

/-- The actual Fourier multiplier energy `ℰ_a(v) = ‖∇v‖₂² - a² ‖v‖₂² + ‖𝟏_S B_a v‖₂²`
for functions `v : ℝ^n → ℝ` on a measurable set (in particular any open Euclidean ball
`S = Metric.ball c R`), extending `Drum.energy` and `Drum.mass` from `Stacks.Core`. -/
def ballMultiplierEnergy {n : ℕ} (S : Set (Euc n)) (a : ℝ) (v : Euc n → ℝ) : ℝ :=
  open Classical in
  if hv : MemLp (fun y : Euc n => (v y : ℂ)) 2 (volume : Measure (Euc n)) then
    Drum.energy v - a ^ 2 * Drum.mass v +
      ∫ y in S, ‖(ballFourierMultiplier n a hv.toLp : Euc n → ℂ) y‖ ^ 2
  else
    Drum.energy v - a ^ 2 * Drum.mass v

theorem ballMultiplierEnergy_of_memLp {n : ℕ} (S : Set (Euc n)) (a : ℝ) {v : Euc n → ℝ}
    (hv : MemLp (fun y : Euc n => (v y : ℂ)) 2 (volume : Measure (Euc n))) :
    ballMultiplierEnergy S a v =
      Drum.energy v - a ^ 2 * Drum.mass v +
        ∫ y in S, ‖(ballFourierMultiplier n a hv.toLp : Euc n → ℂ) y‖ ^ 2 := by
  simp [ballMultiplierEnergy, hv]

theorem ballMultiplierEnergy_eq_indicatorL2 {n : ℕ} {S : Set (Euc n)} (hS : MeasurableSet S)
    (a : ℝ) {v : Euc n → ℝ}
    (hv : MemLp (fun y : Euc n => (v y : ℂ)) 2 (volume : Measure (Euc n))) :
    ballMultiplierEnergy S a v =
      Drum.energy v - a ^ 2 * Drum.mass v +
        ‖indicatorL2 S hS (ballFourierMultiplier n a hv.toLp)‖ ^ 2 := by
  rw [ballMultiplierEnergy_of_memLp S a hv, norm_sq_indicatorL2]

@[simp]
theorem ballMultiplierEnergy_zero_param {n : ℕ} (S : Set (Euc n)) (v : Euc n → ℝ) :
    ballMultiplierEnergy S 0 v = Drum.energy v := by
  open Classical in
  by_cases hv : MemLp (fun y : Euc n => (v y : ℂ)) 2 (volume : Measure (Euc n))
  · rw [ballMultiplierEnergy_of_memLp S 0 hv]
    have hz : (ballFourierMultiplier n 0 hv.toLp : Euc n → ℂ) =ᵐ[volume] 0 := by
      rw [ballFourierMultiplier_zero]
      exact Lp.coeFn_zero ℂ 2 _
    have hint0 : ∫ y in S, ‖(ballFourierMultiplier n 0 hv.toLp : Euc n → ℂ) y‖ ^ 2 = 0 := by
      have hsub :
          (fun y : Euc n => ‖(ballFourierMultiplier n 0 hv.toLp : Euc n → ℂ) y‖ ^ 2) =ᵐ[volume.restrict S] 0 := by
        filter_upwards [ae_restrict_of_ae hz] with y hy
        change ‖(ballFourierMultiplier n 0 hv.toLp : Euc n → ℂ) y‖ ^ 2 = 0
        rw [hy]
        simp
      rw [integral_congr_ae hsub]
      simp
    rw [hint0]
    ring
  · simp [ballMultiplierEnergy, hv]

/-- Spectral `L²` form of `ℰ_a`: given `v ∈ L²(ℝ^n)` with frequency-weighted Dirichlet energy
`∫ ‖2π η‖² |𝓕 v(η)|² dη`, Plancherel cancels the low frequencies `‖2π η‖ ≤ a` and yields
`ℰ_a(v) = ∫_{‖2π η‖ > a} (‖2π η‖² - a²) |𝓕 v(η)|² dη - ∫_{Sᶜ} |B_a v(y)|² dy`,
establishing the Plancherel equivalence of Theorem 1.3. -/
theorem plancherel_energy_splitting {n : ℕ} {S : Set (Euc n)} (hS : MeasurableSet S)
    (a : ℝ) (v : L2Euc n)
    (hgrad : Integrable (fun η : Euc n =>
      ‖(2 * Real.pi) • η‖ ^ 2 * ‖(fourierL2 n v : Euc n → ℂ) η‖ ^ 2)) :
    (∫ η : Euc n, ‖(2 * Real.pi) • η‖ ^ 2 * ‖(fourierL2 n v : Euc n → ℂ) η‖ ^ 2) - a ^ 2 * ‖v‖ ^ 2 +
        ‖indicatorL2 S hS (ballFourierMultiplier n a v)‖ ^ 2 =
      (∫ η : Euc n, max (‖(2 * Real.pi) • η‖ ^ 2 - a ^ 2) 0 * ‖(fourierL2 n v : Euc n → ℂ) η‖ ^ 2) -
        ∫ y in Sᶜ, ‖(ballFourierMultiplier n a v : Euc n → ℂ) y‖ ^ 2 := by
  have hsplit_S : ‖indicatorL2 S hS (ballFourierMultiplier n a v)‖ ^ 2 =
      ‖ballFourierMultiplier n a v‖ ^ 2 -
        ∫ y in Sᶜ, ‖(ballFourierMultiplier n a v : Euc n → ℂ) y‖ ^ 2 := by
    have hsum := norm_sq_indicatorL2_add_compl S hS (ballFourierMultiplier n a v)
    rw [norm_sq_indicatorL2 Sᶜ hS.compl] at hsum
    linarith
  rw [hsplit_S, ← (fourierL2 n).norm_map v, ← (fourierL2 n).norm_map (ballFourierMultiplier n a v)]
  rw [norm_sq_L2Euc (fourierL2 n v), norm_sq_L2Euc (fourierL2 n (ballFourierMultiplier n a v))]
  have hv_int : Integrable (fun η : Euc n => ‖(fourierL2 n v : Euc n → ℂ) η‖ ^ 2) :=
    integrable_norm_sq_L2Euc (fourierL2 n v)
  have hBa_eq :
      ∫ η : Euc n, ‖(fourierL2 n (ballFourierMultiplier n a v) : Euc n → ℂ) η‖ ^ 2 =
        ∫ η : Euc n,
          (hemisphereSymbol a ((2 * Real.pi) • η)) ^ 2 * ‖(fourierL2 n v : Euc n → ℂ) η‖ ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [fourier_ballFourierMultiplier a v] with η hη
    rw [hη, norm_mul, mul_pow, rescaledHemisphere, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hsym_cont : Continuous (fun η : Euc n => (hemisphereSymbol a ((2 * Real.pi) • η)) ^ 2) := by
    have hlin : Continuous (fun η : Euc n => (2 * Real.pi) • η) :=
      continuous_id.const_smul (2 * Real.pi)
    exact ((continuous_hemisphereSymbol a).comp hlin).pow 2
  have hBa_int : Integrable (fun η : Euc n =>
      (hemisphereSymbol a ((2 * Real.pi) • η)) ^ 2 * ‖(fourierL2 n v : Euc n → ℂ) η‖ ^ 2) := by
    refine (hv_int.const_mul (a ^ 2)).mono'
      (hsym_cont.aestronglyMeasurable.mul hv_int.aestronglyMeasurable) ?_
    filter_upwards with η
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hle := hemisphereSymbol_le_abs a ((2 * Real.pi) • η)
    calc (hemisphereSymbol a ((2 * Real.pi) • η)) ^ 2
        ≤ |a| ^ 2 := pow_le_pow_left₀ (hemisphereSymbol_nonneg _ _) hle 2
      _ = a ^ 2 := sq_abs a
  rw [hBa_eq, ← integral_const_mul]
  have hsub_int : Integrable (fun η : Euc n =>
      ‖(2 * Real.pi) • η‖ ^ 2 * ‖(fourierL2 n v : Euc n → ℂ) η‖ ^ 2 -
        a ^ 2 * ‖(fourierL2 n v : Euc n → ℂ) η‖ ^ 2) :=
    hgrad.sub (hv_int.const_mul (a ^ 2))
  have hcomb :
      (∫ η : Euc n, ‖(2 * Real.pi) • η‖ ^ 2 * ‖(fourierL2 n v : Euc n → ℂ) η‖ ^ 2) -
        (∫ η : Euc n, a ^ 2 * ‖(fourierL2 n v : Euc n → ℂ) η‖ ^ 2) +
        (∫ η : Euc n,
          (hemisphereSymbol a ((2 * Real.pi) • η)) ^ 2 * ‖(fourierL2 n v : Euc n → ℂ) η‖ ^ 2) =
      ∫ η : Euc n,
        max (‖(2 * Real.pi) • η‖ ^ 2 - a ^ 2) 0 * ‖(fourierL2 n v : Euc n → ℂ) η‖ ^ 2 := by
    rw [← integral_sub hgrad (hv_int.const_mul (a ^ 2)), ← integral_add hsub_int hBa_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
    dsimp only
    have hcancel := freq_excess_add_hemisphereSymbol_sq a ((2 * Real.pi) • η)
    nlinarith
  linarith

/-- Corollary (Plancherel equivalence in Theorem 1.3): positivity of the ball Fourier multiplier energy
is equivalent to `∫_{Sᶜ} |B_a v|² dy < ∫_{‖2π η‖ > a} (‖2π η‖² - a²) |𝓕 v(η)|² dη`. -/
theorem energy_pos_iff_compl_lt_high_freq {n : ℕ} {S : Set (Euc n)} (hS : MeasurableSet S)
    (a : ℝ) (v : L2Euc n)
    (hgrad : Integrable (fun η : Euc n =>
      ‖(2 * Real.pi) • η‖ ^ 2 * ‖(fourierL2 n v : Euc n → ℂ) η‖ ^ 2)) :
    0 < (∫ η : Euc n, ‖(2 * Real.pi) • η‖ ^ 2 * ‖(fourierL2 n v : Euc n → ℂ) η‖ ^ 2) - a ^ 2 * ‖v‖ ^ 2 +
          ‖indicatorL2 S hS (ballFourierMultiplier n a v)‖ ^ 2 ↔
      ∫ y in Sᶜ, ‖(ballFourierMultiplier n a v : Euc n → ℂ) y‖ ^ 2 <
        ∫ η : Euc n,
          max (‖(2 * Real.pi) • η‖ ^ 2 - a ^ 2) 0 * ‖(fourierL2 n v : Euc n → ℂ) η‖ ^ 2 := by
  rw [plancherel_energy_splitting hS a v hgrad]
  exact sub_pos

/-! ## 4. Plancherel bridge for `Drum.mass`, `Drum.energy`, and `ballMultiplierEnergy` on `testFunctions` -/

/-- Unitary Fourier transform on complex Schwartz space `𝓢(ℝ^n, ℂ)`. -/
abbrev fourierSchwartz (n : ℕ) : SchwartzMap (Euc n) ℂ →L[ℂ] SchwartzMap (Euc n) ℂ :=
  SchwartzMap.fourierTransformCLM ℂ

/-- Embedding a smooth compactly supported real test function `v ∈ Drum.testFunctions S`
into complex Schwartz space `𝓢(ℝ^n, ℂ)`. -/
def testFunctionToSchwartz {n : ℕ} {S : Set (Euc n)} {v : Euc n → ℝ}
    (hv : v ∈ Drum.testFunctions S) : SchwartzMap (Euc n) ℂ :=
  (hv.2.1.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (hv.1.of_le (mod_cast le_top)))

theorem toLp_testFunctionToSchwartz {n : ℕ} {S : Set (Euc n)} {v : Euc n → ℝ}
    (hv : v ∈ Drum.testFunctions S) :
    (testFunctionToSchwartz hv).toLp 2 (volume : Measure (Euc n)) =
      (memLp_of_mem_testFunctions hv).toLp _ := by
  apply Lp.ext_iff.mpr
  filter_upwards [(testFunctionToSchwartz hv).coeFn_toLp (p := 2) two_ne_zero volume,
    (memLp_of_mem_testFunctions hv).coeFn_toLp] with y h1 h2
  rw [h1, h2]
  rfl

/-- `Drum.mass v` equals the squared `L²(ℝ^n)` norm of `v`. -/
theorem drum_mass_eq_norm_sq_L2 {n : ℕ} {S : Set (Euc n)} {v : Euc n → ℝ}
    (hv : v ∈ Drum.testFunctions S) :
    Drum.mass v = ‖(memLp_of_mem_testFunctions hv).toLp (fun y => (v y : ℂ))‖ ^ 2 := by
  rw [norm_sq_L2Euc]
  unfold Drum.mass
  refine integral_congr_ae ?_
  filter_upwards [(memLp_of_mem_testFunctions hv).coeFn_toLp] with y hy
  rw [hy, Complex.norm_real, Real.norm_eq_abs, sq_abs]

set_option backward.isDefEq.respectTransparency false in
/-- Plancherel identity for `Drum.energy v`: for every `v ∈ Drum.testFunctions S`,
`∫ |∇v|² = ∫ ‖2π η‖² |𝓕 v(η)|² dη`, with integrability of the frequency-weighted integrand. -/
theorem drum_energy_eq_fourier_integral {n : ℕ} {S : Set (Euc n)} {v : Euc n → ℝ}
    (hv : v ∈ Drum.testFunctions S) :
    Integrable (fun η : Euc n =>
      ‖(2 * Real.pi) • η‖ ^ 2 *
        ‖(fourierL2 n ((memLp_of_mem_testFunctions hv).toLp _) : Euc n → ℂ) η‖ ^ 2) ∧
    Drum.energy v =
      ∫ η : Euc n,
        ‖(2 * Real.pi) • η‖ ^ 2 *
          ‖(fourierL2 n ((memLp_of_mem_testFunctions hv).toLp _) : Euc n → ℂ) η‖ ^ 2 := by
  let φ : SchwartzMap (Euc n) ℂ := testFunctionToSchwartz hv
  let e : Fin n → Euc n := fun i => EuclideanSpace.single i 1
  have hφ_toLp : fourierL2 n ((memLp_of_mem_testFunctions hv).toLp _) =
      (fourierSchwartz n φ).toLp 2 volume := by
    rw [← toLp_testFunctionToSchwartz hv]
    exact SchwartzMap.toLp_fourier_eq φ
  have hcoe_Fφ : (fourierL2 n ((memLp_of_mem_testFunctions hv).toLp _) : Euc n → ℂ) =ᵐ[volume]
      fun η : Euc n => fourierSchwartz n φ η := by
    rw [hφ_toLp]
    exact (fourierSchwartz n φ).coeFn_toLp (p := 2) two_ne_zero volume
  have hpd_apply : ∀ (i : Fin n) (x : Euc n),
      LineDeriv.lineDerivOp (e i) φ x = (Drum.pd i v x : ℂ) := by
    intro i x
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
    have hdiff : DifferentiableAt ℝ v x :=
      (hv.1.differentiable (by decide)) x
    have hfderiv : HasFDerivAt (fun y : Euc n => (v y : ℂ))
        (Complex.ofRealCLM.comp (fderiv ℝ v x)) x :=
      Complex.ofRealCLM.hasFDerivAt.comp x hdiff.hasFDerivAt
    change fderiv ℝ (fun y : Euc n => (v y : ℂ)) x (e i) = (Drum.pd i v x : ℂ)
    rw [hfderiv.fderiv]
    rfl
  have hpd_int : ∀ i : Fin n, Integrable (fun x : Euc n => (Drum.pd i v x) ^ 2) := by
    intro i
    have h2 : Integrable (fun x : Euc n => ‖LineDeriv.lineDerivOp (e i) φ x‖ ^ 2) := by
      have h3 := integrable_norm_sq_L2Euc ((LineDeriv.lineDerivOp (e i) φ).toLp 2 volume)
      refine h3.congr ?_
      filter_upwards [(LineDeriv.lineDerivOp (e i) φ).coeFn_toLp (p := 2) two_ne_zero volume]
        with x hx
      rw [hx]
    refine h2.congr (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [hpd_apply i x, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hF_pd : ∀ (i : Fin n) (η : Euc n),
      ‖fourierSchwartz n (LineDeriv.lineDerivOp (e i) φ) η‖ ^ 2 =
        (2 * Real.pi * η i) ^ 2 * ‖fourierSchwartz n φ η‖ ^ 2 := by
    intro i η
    have hFour : fourierSchwartz n (LineDeriv.lineDerivOp (e i) φ) =
        (2 * Real.pi * Complex.I) •
          SchwartzMap.smulLeftCLM ℂ (fun x : Euc n => ⟪x, e i⟫_ℝ) (fourierSchwartz n φ) :=
      SchwartzMap.fourier_lineDerivOp_eq φ (e i)
    have htemp : (fun x : Euc n => ⟪x, e i⟫_ℝ).HasTemperateGrowth :=
      ((innerSL ℝ).flip (e i)).hasTemperateGrowth
    rw [hFour, smul_apply, SchwartzMap.smulLeftCLM_apply htemp]
    dsimp only [e]
    rw [EuclideanSpace.inner_single_right, one_mul, conj_trivial, Complex.real_smul, smul_eq_mul,
      norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    have hsq : |η.ofLp i| ^ 2 = (η.ofLp i) ^ 2 := sq_abs (η.ofLp i)
    calc (2 * Real.pi * (|η.ofLp i| * ‖fourierSchwartz n φ η‖)) ^ 2
        = (2 * Real.pi) ^ 2 * |η.ofLp i| ^ 2 * ‖fourierSchwartz n φ η‖ ^ 2 := by ring
      _ = (2 * Real.pi * η i) ^ 2 * ‖fourierSchwartz n φ η‖ ^ 2 := by
          rw [hsq]
          ring
  have hF_pd_int : ∀ i : Fin n,
      Integrable (fun η : Euc n => (2 * Real.pi * η i) ^ 2 * ‖fourierSchwartz n φ η‖ ^ 2) := by
    intro i
    have h1 := integrable_norm_sq_L2Euc
      ((fourierSchwartz n (LineDeriv.lineDerivOp (e i) φ)).toLp 2 volume)
    refine h1.congr ?_
    filter_upwards [(fourierSchwartz n (LineDeriv.lineDerivOp (e i) φ)).coeFn_toLp
      (p := 2) two_ne_zero volume] with η hη
    rw [hη, hF_pd i η]
  have hpd_planch : ∀ i : Fin n,
      (∫ x : Euc n, (Drum.pd i v x) ^ 2) =
        ∫ η : Euc n, (2 * Real.pi * η i) ^ 2 * ‖fourierSchwartz n φ η‖ ^ 2 := by
    intro i
    let ψ : SchwartzMap (Euc n) ℂ := LineDeriv.lineDerivOp (e i) φ
    have hspatial : (∫ x : Euc n, (Drum.pd i v x) ^ 2) = ‖ψ.toLp 2 volume‖ ^ 2 := by
      rw [norm_sq_L2Euc]
      refine integral_congr_ae ?_
      filter_upwards [ψ.coeFn_toLp (p := 2) two_ne_zero volume] with x hx
      rw [hx, hpd_apply i x, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hfreq : ‖(fourierSchwartz n ψ).toLp 2 volume‖ ^ 2 =
        ∫ η : Euc n, (2 * Real.pi * η i) ^ 2 * ‖fourierSchwartz n φ η‖ ^ 2 := by
      rw [norm_sq_L2Euc]
      refine integral_congr_ae ?_
      filter_upwards [(fourierSchwartz n ψ).coeFn_toLp (p := 2) two_ne_zero volume] with η hη
      rw [hη, hF_pd i η]
    have hpl : ‖ψ.toLp 2 volume‖ = ‖(fourierSchwartz n ψ).toLp 2 volume‖ := by
      rw [← Lp.norm_fourier_eq (ψ.toLp 2 volume), SchwartzMap.toLp_fourier_eq ψ]
      rfl
    rw [hspatial, hpl, hfreq]
  have hsum_norm : ∀ η : Euc n,
      (∑ i : Fin n, (2 * Real.pi * η i) ^ 2 * ‖fourierSchwartz n φ η‖ ^ 2) =
        ‖(2 * Real.pi) • η‖ ^ 2 * ‖fourierSchwartz n φ η‖ ^ 2 := by
    intro η
    rw [← Finset.sum_mul, norm_smul, Real.norm_eq_abs, abs_of_pos Real.two_pi_pos, mul_pow,
      EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hfreq_int_φ :
      Integrable (fun η : Euc n => ‖(2 * Real.pi) • η‖ ^ 2 * ‖fourierSchwartz n φ η‖ ^ 2) := by
    have hsum := integrable_finsetSum Finset.univ (fun i _ => hF_pd_int i)
    exact hsum.congr (Filter.Eventually.of_forall hsum_norm)
  have hfreq_int : Integrable (fun η : Euc n =>
      ‖(2 * Real.pi) • η‖ ^ 2 *
        ‖(fourierL2 n ((memLp_of_mem_testFunctions hv).toLp _) : Euc n → ℂ) η‖ ^ 2) := by
    refine hfreq_int_φ.congr ?_
    filter_upwards [hcoe_Fφ] with η hη
    rw [hη]
  refine ⟨hfreq_int, ?_⟩
  unfold Drum.energy Drum.gradSq
  rw [integral_finsetSum Finset.univ (fun i _ => hpd_int i)]
  simp_rw [hpd_planch]
  rw [← integral_finsetSum Finset.univ (fun i _ => hF_pd_int i)]
  refine (integral_congr_ae (Filter.Eventually.of_forall hsum_norm)).trans ?_
  refine integral_congr_ae ?_
  filter_upwards [hcoe_Fφ] with η hη
  rw [hη]

/-- **Exact Plancherel equivalence of Theorem 1.3** (`\eqref{eq:energy}`, lines 153–161)
for the actual `ballMultiplierEnergy` on smooth compactly supported functions `v ∈ Drum.testFunctions S`:
`ballMultiplierEnergy S a v > 0` holds if and only if
`∫_{Sᶜ} |B_a v|² dy < ∫_{‖2π η‖ > a} (‖2π η‖² - a²) |𝓕 v(η)|² dη`. -/
theorem ballMultiplierEnergy_pos_iff_plancherel {n : ℕ} {S : Set (Euc n)} (hS : MeasurableSet S)
    (a : ℝ) {v : Euc n → ℝ} (hv : v ∈ Drum.testFunctions S) :
    0 < ballMultiplierEnergy S a v ↔
      ∫ y in Sᶜ,
          ‖(ballFourierMultiplier n a ((memLp_of_mem_testFunctions hv).toLp _) : Euc n → ℂ) y‖ ^ 2 <
        ∫ η : Euc n,
          max (‖(2 * Real.pi) • η‖ ^ 2 - a ^ 2) 0 *
            ‖(fourierL2 n ((memLp_of_mem_testFunctions hv).toLp _) : Euc n → ℂ) η‖ ^ 2 := by
  obtain ⟨hgrad_int, hgrad_eq⟩ := drum_energy_eq_fourier_integral hv
  rw [ballMultiplierEnergy_eq_indicatorL2 hS a (memLp_of_mem_testFunctions hv),
    drum_mass_eq_norm_sq_L2 hv, hgrad_eq]
  exact energy_pos_iff_compl_lt_high_freq hS a _ hgrad_int

end Stacks.Stationary
end
