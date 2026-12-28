-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.StationaryMultiplier

@[expose] public section

open MeasureTheory Set Filter Topology Drum
open scoped ENNReal ContDiff BigOperators InnerProductSpace

noncomputable section

namespace Stacks.Stationary

/-! ## 1. Combined entire profile `P(w) = G(1 - w²) + w F(1 - w²)` -/

/-- The combined complex profile `P(w) = G(1 - w²) + w F(1 - w²)` encoding both radial Fourier
transforms `v̂(ξ) = F(|ξ|²)` and `ẑ(ξ) = G(|ξ|²)`. -/
def combinedProfile (F G : ℂ → ℂ) (w : ℂ) : ℂ :=
  G (1 - w ^ 2) + w * F (1 - w ^ 2)

/-- If `F` and `G` are entire, then `P(w) = G(1 - w²) + w F(1 - w²)` is entire. -/
theorem differentiable_combinedProfile {F G : ℂ → ℂ}
    (hF : Differentiable ℂ F) (hG : Differentiable ℂ G) :
    Differentiable ℂ (combinedProfile F G) := by
  unfold combinedProfile
  have harg : Differentiable ℂ (fun w : ℂ => (1 : ℂ) - w ^ 2) :=
    (differentiable_const (1 : ℂ)).sub (differentiable_id.pow 2)
  exact (hG.comp harg).add (differentiable_id.mul (hF.comp harg))

theorem combinedProfile_even_part (F G : ℂ → ℂ) (w : ℂ) :
    combinedProfile F G w + combinedProfile F G (-w) = 2 * G (1 - w ^ 2) := by
  unfold combinedProfile
  rw [neg_sq]
  ring

theorem combinedProfile_odd_part (F G : ℂ → ℂ) (w : ℂ) :
    combinedProfile F G w - combinedProfile F G (-w) = 2 * w * F (1 - w ^ 2) := by
  unfold combinedProfile
  rw [neg_sq]
  ring

/-- Vanishing of `P` on `ℂ` forces `G = 0` everywhere and, via the odd part of `P` and continuity
at `1`, forces `F = 0` everywhere (§2). -/
theorem profiles_eq_zero_of_combinedProfile_eq_zero {F G : ℂ → ℂ}
    (hF_cont : ContinuousAt F 1) (hP : ∀ w : ℂ, combinedProfile F G w = 0) :
    (∀ z : ℂ, F z = 0) ∧ (∀ z : ℂ, G z = 0) := by
  have hG0 : ∀ z : ℂ, G z = 0 := by
    intro z
    set w : ℂ := (1 - z) ^ ((2 : ℕ)⁻¹ : ℂ)
    have hw : w ^ 2 = 1 - z := Complex.cpow_nat_inv_pow (1 - z) two_ne_zero
    have hev := combinedProfile_even_part F G w
    rw [hP w, hP (-w), add_zero, hw, sub_sub_cancel] at hev
    exact (mul_eq_zero.mp hev.symm).resolve_left two_ne_zero
  have hF_ne1 : ∀ z : ℂ, z ≠ 1 → F z = 0 := by
    intro z hz
    set w : ℂ := (1 - z) ^ ((2 : ℕ)⁻¹ : ℂ)
    have hw : w ^ 2 = 1 - z := Complex.cpow_nat_inv_pow (1 - z) two_ne_zero
    have hw_ne : w ≠ 0 := by
      intro h0
      rw [h0, zero_pow two_ne_zero] at hw
      exact hz (sub_eq_zero.mp hw.symm).symm
    have hodd := combinedProfile_odd_part F G w
    rw [hP w, hP (-w), sub_zero, hw, sub_sub_cancel] at hodd
    have h2w : 2 * w ≠ 0 := mul_ne_zero two_ne_zero hw_ne
    exact (mul_eq_zero.mp hodd.symm).resolve_left h2w
  refine ⟨?_, hG0⟩
  intro z
  by_cases hz : z = 1
  · subst hz
    let seq : ℕ → ℂ := fun k => 1 + 1 / ((k : ℂ) + 1)
    have hseq_ne : ∀ k : ℕ, seq k ≠ 1 := by
      intro k hk
      have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hden : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast hpos.ne'
      have h1 : (1 : ℂ) / ((k : ℂ) + 1) = 0 := by
        calc (1 : ℂ) / ((k : ℂ) + 1) = seq k - 1 := by dsimp [seq]; ring
          _ = 1 - 1 := by rw [hk]
          _ = 0 := sub_self 1
      exact one_div_ne_zero hden h1
    have hseq_lim : Tendsto seq atTop (𝓝 (1 : ℂ)) := by
      have hreal : Tendsto (fun k : ℕ => (1 : ℝ) + 1 / ((k : ℝ) + 1)) atTop (𝓝 (1 : ℝ)) := by
        have hadd := (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
        rwa [add_zero] at hadd
      have hcomp := (Complex.continuous_ofReal.tendsto 1).comp hreal
      convert hcomp using 1
      ext k
      simp [seq]
    have hF_lim : Tendsto (F ∘ seq) atTop (𝓝 (F 1)) := hF_cont.tendsto.comp hseq_lim
    have hF_zero : F ∘ seq = fun _ => (0 : ℂ) := by
      ext k
      exact hF_ne1 (seq k) (hseq_ne k)
    rw [hF_zero] at hF_lim
    exact tendsto_nhds_unique hF_lim tendsto_const_nhds
  · exact hF_ne1 z hz

/-! ## 2. Polar representation identity (2.1) and polarized bilinear frequency variation -/

/-- Surface area `σ_{m-1} = m ω_m` of the unit sphere in `ℝ^m` (with `σ_0 = 2` for `m = 1`). -/
def unitSphereArea (m : ℕ) : ℝ :=
  (m : ℝ) * Drum.unitBallVol m

theorem unitSphereArea_pos {m : ℕ} (hm : 1 ≤ m) : 0 < unitSphereArea m := by
  unfold unitSphereArea Drum.unitBallVol
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  have hball_pos : 0 < (volume (Metric.ball (0 : Euc m) 1)).toReal :=
    ENNReal.toReal_pos
      (Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self one_pos⟩).ne'
      measure_ball_lt_top.ne
  exact mul_pos hm_pos hball_pos

/-- Spectral Plancherel form of `ℒ_1(v, z)` on `ℝ^m` for radial transforms `v̂(ξ) = F(|ξ|²)`, `ẑ(ξ) = G(|ξ|²)`. -/
def spectralLagrangian (m : ℕ) (F G : ℂ → ℂ) : ℝ :=
  ∫ ξ : Euc m,
    ((‖ξ‖ ^ 2 - 1) * ‖F (‖ξ‖ ^ 2 : ℂ)‖ ^ 2 +
      2 * hemisphereSymbol 1 ξ * (F (‖ξ‖ ^ 2 : ℂ) * starRingEnd ℂ (G (‖ξ‖ ^ 2 : ℂ))).re -
      ‖G (‖ξ‖ ^ 2 : ℂ)‖ ^ 2)

/-- Polarized symmetric bilinear spectral variation on `ℝ^m` for radial pairs `(F₁, G₁)` and `(F₂, G₂)`. -/
def spectralVariation (m : ℕ) (F₁ G₁ F₂ G₂ : ℂ → ℂ) : ℝ :=
  ∫ ξ : Euc m,
    ((‖ξ‖ ^ 2 - 1) * (F₁ (‖ξ‖ ^ 2 : ℂ) * starRingEnd ℂ (F₂ (‖ξ‖ ^ 2 : ℂ))).re +
      hemisphereSymbol 1 ξ *
        ((F₁ (‖ξ‖ ^ 2 : ℂ) * starRingEnd ℂ (G₂ (‖ξ‖ ^ 2 : ℂ))).re +
         (F₂ (‖ξ‖ ^ 2 : ℂ) * starRingEnd ℂ (G₁ (‖ξ‖ ^ 2 : ℂ))).re) -
      (G₁ (‖ξ‖ ^ 2 : ℂ) * starRingEnd ℂ (G₂ (‖ξ‖ ^ 2 : ℂ))).re)

theorem spectralVariation_self (m : ℕ) (F G : ℂ → ℂ) :
    spectralVariation m F G F G = spectralLagrangian m F G := by
  unfold spectralVariation spectralLagrangian
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  dsimp only
  have hre_sq : ∀ z : ℂ, (z * starRingEnd ℂ z).re = ‖z‖ ^ 2 := by
    intro z
    rw [Complex.mul_conj]
    norm_cast
    exact Complex.normSq_eq_norm_sq z
  rw [hre_sq (F (‖ξ‖ ^ 2 : ℂ)), hre_sq (G (‖ξ‖ ^ 2 : ℂ))]
  ring

/-- Exponent conversion `(c / y) * y^{m-1} = c * (y²)^{m/2 - 1}` for `y > 0` and `m ≥ 1`. -/
private lemma jacobian_power_exponent {m : ℕ} (hm : 1 ≤ m) {y : ℝ} (hy : 0 < y) (c : ℝ) :
    (c / y) * y ^ (m - 1) = c * (y ^ 2) ^ ((m : ℝ) / 2 - 1) := by
  have hy0 : 0 ≤ y := hy.le
  have hy2 : y ^ 2 = y ^ (2 : ℝ) := (Real.rpow_two y).symm
  rw [hy2, ← Real.rpow_mul hy0 2 ((m : ℝ) / 2 - 1)]
  have hexp : (2 : ℝ) * ((m : ℝ) / 2 - 1) = ((m - 1 : ℕ) : ℝ) - 1 := by
    rw [Nat.cast_sub hm, Nat.cast_one]
    ring
  rw [hexp, Real.rpow_sub hy, Real.rpow_one, Real.rpow_natCast]
  field_simp [hy.ne']

/-- Change of variables `q = √(1 + k²)` above the cutoff `q > 1`. -/
private lemma integral_above_cutoff {m : ℕ} (hm : 1 ≤ m) (Ψ : ℝ → ℝ) :
    (∫ q in Set.Ioi (1 : ℝ), q ^ (m - 1) * Ψ (q ^ 2)) =
      ∫ k in Set.Ioi (0 : ℝ), k * (1 + k ^ 2) ^ ((m : ℝ) / 2 - 1) * Ψ (1 + k ^ 2) := by
  let f : ℝ → ℝ := fun k => Real.sqrt (1 + k ^ 2)
  let f' : ℝ → ℝ := fun k => k / Real.sqrt (1 + k ^ 2)
  have himg : f '' Set.Ioi (0 : ℝ) = Set.Ioi (1 : ℝ) := by
    ext q
    simp only [Set.mem_image, Set.mem_Ioi, f]
    constructor
    · rintro ⟨k, hk, rfl⟩
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ < Real.sqrt (1 + k ^ 2) := Real.sqrt_lt_sqrt zero_le_one (by nlinarith)
    · intro hq
      refine ⟨Real.sqrt (q ^ 2 - 1), Real.sqrt_pos.mpr (by nlinarith), ?_⟩
      have hge : 0 ≤ q ^ 2 - 1 := by nlinarith
      rw [Real.sq_sqrt hge, add_sub_cancel, Real.sqrt_sq (by linarith)]
  have hderiv : ∀ k ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt f (f' k) (Set.Ioi 0) k := by
    intro k _
    have hpos : 0 < 1 + k ^ 2 := by positivity
    have h1 : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * k) k := by
      simpa using (hasDerivAt_pow 2 k).const_add 1
    have h2 := h1.sqrt hpos.ne'
    have heq : 2 * k / (2 * Real.sqrt (1 + k ^ 2)) = f' k := by
      dsimp [f']
      ring
    rw [heq] at h2
    exact h2.hasDerivWithinAt
  have hinj : Set.InjOn f (Set.Ioi 0) := by
    intro k₁ hk₁ k₂ hk₂ hfeq
    have hk₁_pos : 0 < k₁ := hk₁
    have hk₂_pos : 0 < k₂ := hk₂
    have hsq : (Real.sqrt (1 + k₁ ^ 2)) ^ 2 = (Real.sqrt (1 + k₂ ^ 2)) ^ 2 :=
      congrArg (· ^ 2) hfeq
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq
    nlinarith
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj
    (fun q => q ^ (m - 1) * Ψ (q ^ 2))]
  refine setIntegral_congr_fun measurableSet_Ioi fun k hk => ?_
  have hk_pos : 0 < k := hk
  have hf_pos : 0 < f k := Real.sqrt_pos.mpr (by positivity)
  have hf_sq : (f k) ^ 2 = 1 + k ^ 2 := Real.sq_sqrt (by positivity)
  have habs : |f' k| = k / f k := abs_of_pos (div_pos hk_pos hf_pos)
  rw [smul_eq_mul, habs, ← mul_assoc, jacobian_power_exponent hm hf_pos k, hf_sq]

/-- Change of variables `q = √(1 - t²)` below the cutoff `0 < q < 1`. -/
private lemma integral_below_cutoff {m : ℕ} (hm : 1 ≤ m) (Ψ : ℝ → ℝ) :
    (∫ q in Set.Ioo (0 : ℝ) 1, q ^ (m - 1) * Ψ (q ^ 2)) =
      ∫ t in Set.Ioo (0 : ℝ) 1, t * (1 - t ^ 2) ^ ((m : ℝ) / 2 - 1) * Ψ (1 - t ^ 2) := by
  let f : ℝ → ℝ := fun t => Real.sqrt (1 - t ^ 2)
  let f' : ℝ → ℝ := fun t => -t / Real.sqrt (1 - t ^ 2)
  have himg : f '' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
    ext q
    simp only [Set.mem_image, Set.mem_Ioo, f]
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      refine ⟨Real.sqrt_pos.mpr (by nlinarith), ?_⟩
      calc Real.sqrt (1 - t ^ 2) < Real.sqrt 1 := Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith)
        _ = 1 := Real.sqrt_one
    · rintro ⟨hq0, hq1⟩
      have hsub : 0 < 1 - q ^ 2 := by nlinarith
      refine ⟨Real.sqrt (1 - q ^ 2), ⟨Real.sqrt_pos.mpr hsub, ?_⟩, ?_⟩
      · calc Real.sqrt (1 - q ^ 2) < Real.sqrt 1 := Real.sqrt_lt_sqrt hsub.le (by nlinarith)
          _ = 1 := Real.sqrt_one
      · rw [Real.sq_sqrt hsub.le, sub_sub_cancel, Real.sqrt_sq hq0.le]
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivWithinAt f (f' t) (Set.Ioo 0 1) t := by
    rintro t ⟨ht0, ht1⟩
    have hpos : 0 < 1 - t ^ 2 := by nlinarith
    have h1 : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-(2 * t)) t := by
      have hd := (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_pow 2 t)
      simpa using hd
    have h2 := h1.sqrt hpos.ne'
    have heq : -(2 * t) / (2 * Real.sqrt (1 - t ^ 2)) = f' t := by
      dsimp [f']
      ring
    rw [heq] at h2
    exact h2.hasDerivWithinAt
  have hinj : Set.InjOn f (Set.Ioo 0 1) := by
    rintro t₁ ⟨ht₁0, ht₁1⟩ t₂ ⟨ht₂0, ht₂1⟩ hfeq
    have hsq : (Real.sqrt (1 - t₁ ^ 2)) ^ 2 = (Real.sqrt (1 - t₂ ^ 2)) ^ 2 :=
      congrArg (· ^ 2) hfeq
    rw [Real.sq_sqrt (by nlinarith), Real.sq_sqrt (by nlinarith)] at hsq
    nlinarith
  conv_lhs => rw [← himg]
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj
    (fun q => q ^ (m - 1) * Ψ (q ^ 2))]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  rcases ht with ⟨ht0, ht1⟩
  have hf_pos : 0 < f t := Real.sqrt_pos.mpr (by nlinarith)
  have hf_sq : (f t) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (by nlinarith)
  have habs : |f' t| = t / f t := by
    dsimp [f']
    rw [neg_div, abs_neg, abs_of_pos (div_pos ht0 hf_pos)]
  rw [smul_eq_mul, habs, ← mul_assoc, jacobian_power_exponent hm hf_pos t, hf_sq]

/-- **Polarized bilinear representation identity** on `ℝ^m`: for real-on-`ℝ` radial profiles
`(F₁, G₁)` and `(F₂, G₂)`, polar integration splits `-spectralVariation / σ_{m-1}` into the
high-frequency `P₁(ik) P₂(ik)` integral and low-frequency `P₁(-t) P₂(-t)` integral. -/
theorem spectralVariation_representation {m : ℕ} (hm : 1 ≤ m) {F₁ G₁ F₂ G₂ : ℂ → ℂ}
    (hF₁ : ∀ s : ℝ, (F₁ s).im = 0) (hG₁ : ∀ s : ℝ, (G₁ s).im = 0)
    (hF₂ : ∀ s : ℝ, (F₂ s).im = 0) (hG₂ : ∀ s : ℝ, (G₂ s).im = 0)
    (hint : Integrable (fun ξ : Euc m =>
      (‖ξ‖ ^ 2 - 1) * (F₁ (‖ξ‖ ^ 2 : ℂ) * starRingEnd ℂ (F₂ (‖ξ‖ ^ 2 : ℂ))).re +
        hemisphereSymbol 1 ξ *
          ((F₁ (‖ξ‖ ^ 2 : ℂ) * starRingEnd ℂ (G₂ (‖ξ‖ ^ 2 : ℂ))).re +
           (F₂ (‖ξ‖ ^ 2 : ℂ) * starRingEnd ℂ (G₁ (‖ξ‖ ^ 2 : ℂ))).re) -
        (G₁ (‖ξ‖ ^ 2 : ℂ) * starRingEnd ℂ (G₂ (‖ξ‖ ^ 2 : ℂ))).re)) :
    -spectralVariation m F₁ G₁ F₂ G₂ / unitSphereArea m =
      (∫ k in Set.Ioi (0 : ℝ),
        k * (1 + k ^ 2) ^ ((m : ℝ) / 2 - 1) *
          (combinedProfile F₁ G₁ (Complex.I * k) *
            combinedProfile F₂ G₂ (Complex.I * k)).re) +
      (∫ t in Set.Ioo (0 : ℝ) 1,
        t * (1 - t ^ 2) ^ ((m : ℝ) / 2 - 1) *
          ((combinedProfile F₁ G₁ (-t)).re * (combinedProfile F₂ G₂ (-t)).re)) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let Ψ : ℝ → ℝ := fun s =>
    (G₁ s).re * (G₂ s).re -
      Real.sqrt (max (1 - s) 0) * ((F₁ s).re * (G₂ s).re + (F₂ s).re * (G₁ s).re) +
      (1 - s) * ((F₁ s).re * (F₂ s).re)
  have hre_mul : ∀ {z w : ℂ}, z.im = 0 → w.im = 0 → (z * starRingEnd ℂ w).re = z.re * w.re := by
    intro z w hz hw
    simp [Complex.mul_re, hz, hw]
  have hpt : ∀ ξ : Euc m,
      -((‖ξ‖ ^ 2 - 1) * (F₁ (‖ξ‖ ^ 2 : ℂ) * starRingEnd ℂ (F₂ (‖ξ‖ ^ 2 : ℂ))).re +
        hemisphereSymbol 1 ξ *
          ((F₁ (‖ξ‖ ^ 2 : ℂ) * starRingEnd ℂ (G₂ (‖ξ‖ ^ 2 : ℂ))).re +
           (F₂ (‖ξ‖ ^ 2 : ℂ) * starRingEnd ℂ (G₁ (‖ξ‖ ^ 2 : ℂ))).re) -
        (G₁ (‖ξ‖ ^ 2 : ℂ) * starRingEnd ℂ (G₂ (‖ξ‖ ^ 2 : ℂ))).re) =
      Ψ (‖ξ‖ ^ 2) := by
    intro ξ
    have hs : (↑‖ξ‖ ^ 2 : ℂ) = ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hs]
    rw [hre_mul (hF₁ _) (hF₂ _), hre_mul (hF₁ _) (hG₂ _),
      hre_mul (hF₂ _) (hG₁ _), hre_mul (hG₁ _) (hG₂ _)]
    dsimp [Ψ, hemisphereSymbol]
    rw [one_pow]
    ring
  have hint_rad : Integrable (fun ξ : Euc m => Ψ (‖ξ‖ ^ 2)) :=
    hint.neg.congr (Filter.Eventually.of_forall hpt)
  have hint_q : IntegrableOn (fun q : ℝ => q ^ (m - 1) * Ψ (q ^ 2)) (Set.Ioi 0) := by
    have h1 := (MeasureTheory.integrable_fun_norm_addHaar (volume : Measure (Euc m))
      (f := fun q : ℝ => Ψ (q ^ 2))).mp hint_rad
    simpa [finrank_euclideanSpace_fin, smul_eq_mul] using h1
  have hpolar : -spectralVariation m F₁ G₁ F₂ G₂ =
      unitSphereArea m * ∫ q in Set.Ioi (0 : ℝ), q ^ (m - 1) * Ψ (q ^ 2) := by
    unfold spectralVariation
    rw [← integral_neg]
    have heq : (∫ ξ : Euc m, -(
        (‖ξ‖ ^ 2 - 1) * (F₁ (‖ξ‖ ^ 2 : ℂ) * starRingEnd ℂ (F₂ (‖ξ‖ ^ 2 : ℂ))).re +
          hemisphereSymbol 1 ξ *
            ((F₁ (‖ξ‖ ^ 2 : ℂ) * starRingEnd ℂ (G₂ (‖ξ‖ ^ 2 : ℂ))).re +
             (F₂ (‖ξ‖ ^ 2 : ℂ) * starRingEnd ℂ (G₁ (‖ξ‖ ^ 2 : ℂ))).re) -
          (G₁ (‖ξ‖ ^ 2 : ℂ) * starRingEnd ℂ (G₂ (‖ξ‖ ^ 2 : ℂ))).re)) =
        ∫ ξ : Euc m, Ψ (‖ξ‖ ^ 2) :=
      integral_congr_ae (Filter.Eventually.of_forall hpt)
    rw [heq]
    have hhaar := MeasureTheory.integral_fun_norm_addHaar (volume : Measure (Euc m))
      (fun q : ℝ => Ψ (q ^ 2))
    simp only [finrank_euclideanSpace_fin, nsmul_eq_mul, smul_eq_mul] at hhaar
    rw [hhaar]
    unfold unitSphereArea Drum.unitBallVol Measure.real
    ring
  have hσ_ne : unitSphereArea m ≠ 0 := (unitSphereArea_pos hm).ne'
  rw [hpolar, mul_div_cancel_left₀ _ hσ_ne]
  have hsplit : (∫ q in Set.Ioi (0 : ℝ), q ^ (m - 1) * Ψ (q ^ 2)) =
      (∫ q in Set.Ioi (1 : ℝ), q ^ (m - 1) * Ψ (q ^ 2)) +
      (∫ q in Set.Ioo (0 : ℝ) 1, q ^ (m - 1) * Ψ (q ^ 2)) := by
    have hunion : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) :=
      (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioi (1 : ℝ)) := Set.Ioc_disjoint_Ioi le_rfl
    rw [hunion, setIntegral_union hdisj measurableSet_Ioi
      (hint_q.mono_set Set.Ioc_subset_Ioi_self)
      (hint_q.mono_set (Set.Ioi_subset_Ioi zero_le_one)),
      MeasureTheory.integral_Ioc_eq_integral_Ioo, add_comm]
  rw [hsplit, integral_above_cutoff hm Ψ, integral_below_cutoff hm Ψ]
  congr 1
  · refine setIntegral_congr_fun measurableSet_Ioi fun k hk => ?_
    congr 1
    have harg : (1 : ℂ) - (Complex.I * (k : ℂ)) ^ 2 = ((1 + k ^ 2 : ℝ) : ℂ) := by
      push_cast
      rw [mul_pow, Complex.I_sq]
      ring
    have hk_pos : 0 < k := hk
    have hmax0 : max (1 - (1 + k ^ 2)) 0 = 0 := max_eq_right (by nlinarith)
    dsimp [Ψ, combinedProfile]
    rw [harg, hmax0, Real.sqrt_zero]
    simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      hF₁ (1 + k ^ 2), hG₁ (1 + k ^ 2), hF₂ (1 + k ^ 2), hG₂ (1 + k ^ 2)]
    ring
  · refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    rcases ht with ⟨ht0, ht1⟩
    congr 1
    have harg : (1 : ℂ) - (-(t : ℂ)) ^ 2 = ((1 - t ^ 2 : ℝ) : ℂ) := by
      push_cast
      ring
    have hmax : max (1 - (1 - t ^ 2)) 0 = t ^ 2 := by
      have heq : 1 - (1 - t ^ 2) = t ^ 2 := by ring
      rw [heq, max_eq_left (sq_nonneg t)]
    dsimp [Ψ, combinedProfile]
    rw [harg, hmax, Real.sqrt_sq ht0.le]
    simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, hF₁ (1 - t ^ 2), hF₂ (1 - t ^ 2)]
    ring

/-- **Representation identity (2.1)** (`\eqref{eq:split}`, §2 lines 195–200):
for any radial Fourier pair `v̂(ξ) = F(|ξ|²)`, `ẑ(ξ) = G(|ξ|²)` real on the real axis,
`(-ℒ(v, z)) / σ_{m-1} = ∫_0^∞ k (1 + k²)^ν Re(P(ik)²) dk + ∫_0^1 t (1 - t²)^ν P(-t)² dt`. -/
theorem representation_identity_split {m : ℕ} (hm : 1 ≤ m) {F G : ℂ → ℂ}
    (hF : ∀ s : ℝ, (F s).im = 0) (hG : ∀ s : ℝ, (G s).im = 0)
    (hint : Integrable (fun ξ : Euc m =>
      (‖ξ‖ ^ 2 - 1) * ‖F (‖ξ‖ ^ 2 : ℂ)‖ ^ 2 +
        2 * hemisphereSymbol 1 ξ * (F (‖ξ‖ ^ 2 : ℂ) * starRingEnd ℂ (G (‖ξ‖ ^ 2 : ℂ))).re -
        ‖G (‖ξ‖ ^ 2 : ℂ)‖ ^ 2)) :
    -spectralLagrangian m F G / unitSphereArea m =
      (∫ k in Set.Ioi (0 : ℝ),
        k * (1 + k ^ 2) ^ ((m : ℝ) / 2 - 1) *
          ((combinedProfile F G (Complex.I * k)) ^ 2).re) +
      (∫ t in Set.Ioo (0 : ℝ) 1,
        t * (1 - t ^ 2) ^ ((m : ℝ) / 2 - 1) *
          ((combinedProfile F G (-t)).re) ^ 2) := by
  rw [← spectralVariation_self]
  have hint' : Integrable (fun ξ : Euc m =>
      (‖ξ‖ ^ 2 - 1) * (F (‖ξ‖ ^ 2 : ℂ) * starRingEnd ℂ (F (‖ξ‖ ^ 2 : ℂ))).re +
        hemisphereSymbol 1 ξ *
          ((F (‖ξ‖ ^ 2 : ℂ) * starRingEnd ℂ (G (‖ξ‖ ^ 2 : ℂ))).re +
           (F (‖ξ‖ ^ 2 : ℂ) * starRingEnd ℂ (G (‖ξ‖ ^ 2 : ℂ))).re) -
        (G (‖ξ‖ ^ 2 : ℂ) * starRingEnd ℂ (G (‖ξ‖ ^ 2 : ℂ))).re) := by
    refine hint.congr (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp only
    have hre_sq : ∀ z : ℂ, (z * starRingEnd ℂ z).re = ‖z‖ ^ 2 := by
      intro z
      rw [Complex.mul_conj]
      norm_cast
      exact Complex.normSq_eq_norm_sq z
    rw [hre_sq (F (‖ξ‖ ^ 2 : ℂ)), hre_sq (G (‖ξ‖ ^ 2 : ℂ))]
    ring
  rw [spectralVariation_representation hm hF hG hF hG hint']
  simp only [sq]

/-! ## 3. Paley–Wiener Laplace transforms, exponential bounds, and admissible variations (Lemma 2.1) -/

/-- Bilateral Laplace transform `P_f(w) = ∫_{ℝ} e^{w r} f(r) dr` of a compactly supported real profile `f`. -/
def laplaceProfile (f : ℝ → ℝ) (w : ℂ) : ℂ :=
  ∫ r : ℝ, Complex.exp (w * (r : ℂ)) * (f r : ℂ)

/-- Even cosh kernel `cosh(√(1 - z) r)` appearing in Lemma 2.1 (`w² = 1 - z`). -/
def evenCoshKernel (z : ℂ) (r : ℝ) : ℂ :=
  Complex.cosh ((1 - z) ^ ((2 : ℕ)⁻¹ : ℂ) * (r : ℂ))

/-- Even divided sinh kernel `sinh(√(1 - z) r) / √(1 - z) = ∫_0^r cosh(√(1 - z) τ) dτ`. -/
def evenSinhDivKernel (z : ℂ) (r : ℝ) : ℂ :=
  ∫ τ in (0 : ℝ)..r, evenCoshKernel z τ

/-- Admissible variation transform `G_η(z) = ∫ cosh(w r) η(r) dr` (`w² = 1 - z`). -/
def variationG (η : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ r : ℝ, evenCoshKernel z r * (η r : ℂ)

/-- Admissible variation transform `F_η(z) = ∫ (sinh(w r) / w) η(r) dr` (`w² = 1 - z`). -/
def variationF (η : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ r : ℝ, evenSinhDivKernel z r * (η r : ℂ)

theorem evenCoshKernel_of_sq_eq {z w : ℂ} (hw : w ^ 2 = 1 - z) (r : ℝ) :
    evenCoshKernel z r = Complex.cosh (w * (r : ℂ)) := by
  unfold evenCoshKernel
  have hsq : ((1 - z) ^ ((2 : ℕ)⁻¹ : ℂ)) ^ 2 = w ^ 2 := by
    rw [Complex.cpow_nat_inv_pow (1 - z) two_ne_zero, hw]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
  · rw [hpos]
  · rw [hneg, neg_mul, Complex.cosh_neg]

theorem evenSinhDivKernel_of_sq_eq {z w : ℂ} (hw : w ^ 2 = 1 - z) (r : ℝ) :
    evenSinhDivKernel z r = ∫ τ in (0 : ℝ)..r, Complex.cosh (w * (τ : ℂ)) := by
  unfold evenSinhDivKernel
  refine intervalIntegral.integral_congr fun τ _ => ?_
  exact evenCoshKernel_of_sq_eq hw τ

theorem continuous_evenCoshKernel_right (z : ℂ) :
    Continuous (evenCoshKernel z : ℝ → ℂ) := by
  unfold evenCoshKernel
  exact Complex.continuous_cosh.comp (continuous_const.mul Complex.continuous_ofReal)

theorem continuous_evenSinhDivKernel_right (z : ℂ) :
    Continuous (evenSinhDivKernel z : ℝ → ℂ) := by
  unfold evenSinhDivKernel
  exact intervalIntegral.continuous_primitive
    (fun a b => (continuous_evenCoshKernel_right z).intervalIntegrable a b) 0

private lemma integrable_continuous_mul_compactSupport {k : ℝ → ℂ} (hk : Continuous k)
    {η : ℝ → ℝ} (hη_supp : HasCompactSupport η) (hη_int : Integrable η) :
    Integrable (fun r : ℝ => k r * (η r : ℂ)) := by
  obtain ⟨C, hC⟩ := hη_supp.isCompact.exists_bound_of_continuousOn hk.continuousOn
  refine (hη_int.norm.const_mul (max C 0)).mono'
    (hk.aestronglyMeasurable.mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hη_int.aestronglyMeasurable)) ?_
  filter_upwards with r
  by_cases hr : r ∈ tsupport η
  · rw [norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right ((hC r hr).trans (le_max_left C 0)) (norm_nonneg _)
  · have h0 : η r = 0 := image_eq_zero_of_notMem_tsupport hr
    simp [h0]

set_option backward.isDefEq.respectTransparency false in
theorem mul_evenSinhDivKernel_one_sub_sq (w : ℂ) (r : ℝ) :
    w * evenSinhDivKernel (1 - w ^ 2) r = Complex.sinh (w * (r : ℂ)) := by
  have hw : w ^ 2 = 1 - (1 - w ^ 2) := by ring
  rw [evenSinhDivKernel_of_sq_eq hw r, ← intervalIntegral.integral_const_mul]
  have hderiv : ∀ τ ∈ Set.uIcc (0 : ℝ) r,
      HasDerivAt (fun t : ℝ => Complex.sinh (w * (t : ℂ)))
        (w * Complex.cosh (w * (τ : ℂ))) τ := by
    intro τ _
    have h1 : HasDerivAt (fun t : ℝ => w * (t : ℂ)) w τ := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := τ)).const_mul w
    have h2 := (Complex.hasDerivAt_sinh (w * (τ : ℂ))).comp τ h1
    simpa [Function.comp_def, mul_comm] using h2
  have hint : IntervalIntegrable (fun τ : ℝ => w * Complex.cosh (w * (τ : ℂ))) volume 0 r := by
    apply Continuous.intervalIntegrable
    exact continuous_const.mul
      (Complex.continuous_cosh.comp (continuous_const.mul Complex.continuous_ofReal))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp

/-- **Lemma 2.1 variation identity**: replacing `f` by any compactly supported integrable `η`
via `(variationF η, variationG η)` produces `combinedProfile (variationF η) (variationG η) w = ∫ e^{w r} η(r) dr`. -/
theorem combinedProfile_variation {η : ℝ → ℝ} (hη_supp : HasCompactSupport η)
    (hη_int : Integrable η) (w : ℂ) :
    combinedProfile (variationF η) (variationG η) w = laplaceProfile η w := by
  unfold combinedProfile variationG variationF laplaceProfile
  have hG_int : Integrable (fun r : ℝ => evenCoshKernel (1 - w ^ 2) r * (η r : ℂ)) :=
    integrable_continuous_mul_compactSupport (continuous_evenCoshKernel_right _) hη_supp hη_int
  have hF_int : Integrable (fun r : ℝ => evenSinhDivKernel (1 - w ^ 2) r * (η r : ℂ)) :=
    integrable_continuous_mul_compactSupport (continuous_evenSinhDivKernel_right _) hη_supp hη_int
  rw [← integral_const_mul, ← integral_add hG_int (hF_int.const_mul w)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
  dsimp only
  have hw : w ^ 2 = 1 - (1 - w ^ 2) := by ring
  rw [← mul_assoc w, mul_evenSinhDivKernel_one_sub_sq w r, evenCoshKernel_of_sq_eq hw r,
    ← add_mul, Complex.cosh_add_sinh]

/-- On real arguments `s ∈ ℝ`, `evenCoshKernel s r` is real (`cosh` for `s ≤ 1`, `cos` for `s > 1`). -/
theorem im_evenCoshKernel_real (s r : ℝ) :
    (evenCoshKernel (s : ℂ) r).im = 0 := by
  rcases le_or_gt s 1 with hs | hs
  · set w : ℂ := (Real.sqrt (1 - s) : ℂ)
    have hw : w ^ 2 = 1 - (s : ℂ) := by
      dsimp [w]
      norm_cast
      rw [Real.sq_sqrt (by linarith)]
    rw [evenCoshKernel_of_sq_eq hw r]
    have hmul : w * (r : ℂ) = ((Real.sqrt (1 - s) * r : ℝ) : ℂ) := by
      dsimp [w]
      push_cast
      rfl
    rw [hmul, ← Complex.ofReal_cosh]
    exact Complex.ofReal_im _
  · set w : ℂ := Complex.I * (Real.sqrt (s - 1) : ℂ)
    have hw : w ^ 2 = 1 - (s : ℂ) := by
      dsimp [w]
      rw [mul_pow, Complex.I_sq]
      have hsq : ((Real.sqrt (s - 1) : ℂ)) ^ 2 = ((s - 1 : ℝ) : ℂ) := by
        norm_cast
        exact Real.sq_sqrt (by linarith)
      rw [hsq]
      push_cast
      ring
    rw [evenCoshKernel_of_sq_eq hw r]
    have hmul : w * (r : ℂ) = ((Real.sqrt (s - 1) * r : ℝ) : ℂ) * Complex.I := by
      dsimp [w]
      push_cast
      ring
    rw [hmul, Complex.cosh_mul_I, ← Complex.ofReal_cos]
    exact Complex.ofReal_im _

theorem im_evenSinhDivKernel_real (s r : ℝ) :
    (evenSinhDivKernel (s : ℂ) r).im = 0 := by
  unfold evenSinhDivKernel
  have heq : (fun τ : ℝ => evenCoshKernel (s : ℂ) τ) =
      fun τ : ℝ => ((evenCoshKernel (s : ℂ) τ).re : ℂ) := by
    ext τ
    apply Complex.ext
    · simp
    · simp [im_evenCoshKernel_real]
  rw [heq, intervalIntegral.integral_ofReal]
  exact Complex.ofReal_im _

/-- Real-valuedness of `variationG η` on the real axis (`∀ s : ℝ, (variationG η s).im = 0`). -/
theorem im_variationG_real (η : ℝ → ℝ) (s : ℝ) :
    (variationG η (s : ℂ)).im = 0 := by
  unfold variationG
  have heq : (fun r : ℝ => evenCoshKernel (s : ℂ) r * (η r : ℂ)) =
      fun r : ℝ => (((evenCoshKernel (s : ℂ) r).re * η r : ℝ) : ℂ) := by
    ext r
    apply Complex.ext
    · simp [Complex.mul_re, im_evenCoshKernel_real]
    · simp [Complex.mul_im, im_evenCoshKernel_real]
  rw [heq, integral_complex_ofReal]
  exact Complex.ofReal_im _

/-- Real-valuedness of `variationF η` on the real axis (`∀ s : ℝ, (variationF η s).im = 0`). -/
theorem im_variationF_real (η : ℝ → ℝ) (s : ℝ) :
    (variationF η (s : ℂ)).im = 0 := by
  unfold variationF
  have heq : (fun r : ℝ => evenSinhDivKernel (s : ℂ) r * (η r : ℂ)) =
      fun r : ℝ => (((evenSinhDivKernel (s : ℂ) r).re * η r : ℝ) : ℂ) := by
    ext r
    apply Complex.ext
    · simp [Complex.mul_re, im_evenSinhDivKernel_real]
    · simp [Complex.mul_im, im_evenSinhDivKernel_real]
  rw [heq, integral_complex_ofReal]
  exact Complex.ofReal_im _

/-- Complex square-root bound `|Im √(1 - w²)| ≤ |Re w|` used in the Paley–Wiener step of Lemma 2.1. -/
theorem abs_im_le_abs_re_of_sq_eq_one_sub_sq {z w : ℂ} (h : z ^ 2 = 1 - w ^ 2) :
    |z.im| ≤ |w.re| := by
  have hsum : z ^ 2 + w ^ 2 = 1 := by
    rw [h]
    ring
  have hre : z.re ^ 2 - z.im ^ 2 + (w.re ^ 2 - w.im ^ 2) = 1 := by
    have h1 := congrArg Complex.re hsum
    simp only [sq, Complex.add_re, Complex.mul_re, Complex.one_re] at h1
    linarith
  have him : z.re * z.im = -(w.re * w.im) := by
    have h1 := congrArg Complex.im hsum
    simp only [sq, Complex.add_im, Complex.mul_im, Complex.one_im] at h1
    linarith
  have h_ure : w.re ^ 2 - z.im ^ 2 = 1 - z.re ^ 2 + w.im ^ 2 := by linarith
  have h_xysq : z.re ^ 2 * z.im ^ 2 = w.re ^ 2 * w.im ^ 2 := by
    calc z.re ^ 2 * z.im ^ 2 = (z.re * z.im) ^ 2 := by ring
      _ = (-(w.re * w.im)) ^ 2 := by rw [him]
      _ = w.re ^ 2 * w.im ^ 2 := by ring
  have hid : (z.im ^ 2 + w.im ^ 2) * (w.re ^ 2 - z.im ^ 2) = z.im ^ 2 := by
    calc (z.im ^ 2 + w.im ^ 2) * (w.re ^ 2 - z.im ^ 2)
        = z.im ^ 2 * (1 - z.re ^ 2 + w.im ^ 2) + w.im ^ 2 * (w.re ^ 2 - z.im ^ 2) := by
          rw [h_ure]; ring
      _ = z.im ^ 2 - z.re ^ 2 * z.im ^ 2 + w.re ^ 2 * w.im ^ 2 := by ring
      _ = z.im ^ 2 := by rw [h_xysq]; ring
  by_cases hy : z.im = 0
  · simp [hy]
  · have hpos : 0 < z.im ^ 2 + w.im ^ 2 :=
      add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hy) (sq_nonneg _)
    have hdiff_nonneg : 0 ≤ w.re ^ 2 - z.im ^ 2 := by
      nlinarith [sq_pos_of_ne_zero hy]
    exact sq_le_sq.mp (by linarith)

/-- Multi-dimensional complex frequency bound `|Re w|² ≤ 1 + |Im ζ|²` when `w² = 1 - ζ · ζ`
(Lemma 2.1, lines 226–230). -/
theorem re_sq_le_one_add_sum_im_sq {m : ℕ} {w : ℂ} {ζ : Fin m → ℂ}
    (hw : w ^ 2 = 1 - ∑ i : Fin m, (ζ i) ^ 2) :
    w.re ^ 2 ≤ 1 + ∑ i : Fin m, (ζ i).im ^ 2 := by
  have hw2 : 2 * w.re ^ 2 = ‖w ^ 2‖ + (w ^ 2).re := by
    have hn : ‖w ^ 2‖ = w.re ^ 2 + w.im ^ 2 := by
      rw [norm_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    have hr : (w ^ 2).re = w.re ^ 2 - w.im ^ 2 := by
      simp [sq, Complex.mul_re]
    linarith
  set Z : ℂ := ∑ i : Fin m, (ζ i) ^ 2
  have hZ_norm : ‖(1 : ℂ) - Z‖ ≤ 1 + ∑ i : Fin m, ((ζ i).re ^ 2 + (ζ i).im ^ 2) := by
    have h1 : ‖(1 : ℂ) - Z‖ ≤ ‖(1 : ℂ)‖ + ‖Z‖ := norm_sub_le 1 Z
    rw [norm_one] at h1
    have h2 : ‖Z‖ ≤ ∑ i : Fin m, ‖(ζ i) ^ 2‖ := norm_sum_le Finset.univ fun i => (ζ i) ^ 2
    have h3 : ∑ i : Fin m, ‖(ζ i) ^ 2‖ = ∑ i : Fin m, ((ζ i).re ^ 2 + (ζ i).im ^ 2) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [norm_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    linarith
  have hZ_re : ((1 : ℂ) - Z).re = 1 - ∑ i : Fin m, ((ζ i).re ^ 2 - (ζ i).im ^ 2) := by
    simp [Z, sq, Complex.sub_re, Complex.mul_re, Finset.sum_sub_distrib]
  rw [hw] at hw2
  have hsum_cancel :
      (1 + ∑ i : Fin m, ((ζ i).re ^ 2 + (ζ i).im ^ 2)) +
        (1 - ∑ i : Fin m, ((ζ i).re ^ 2 - (ζ i).im ^ 2)) =
      2 + 2 * ∑ i : Fin m, (ζ i).im ^ 2 := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  linarith

/-- Exponential-type Paley–Wiener bound `‖G_η(z)‖ ≤ e^{b |Re w|} ∫ |η|` when `supp η ⊆ [-b, b]`
and `w² = 1 - z`. -/
theorem norm_variationG_le_exp {η : ℝ → ℝ} {b : ℝ} (_hb : 0 ≤ b)
    (hsupp : tsupport η ⊆ Set.Icc (-b) b) (hη_int : Integrable η)
    {z w : ℂ} (hw : w ^ 2 = 1 - z) :
    ‖variationG η z‖ ≤ Real.exp (b * |w.re|) * ∫ r : ℝ, |η r| := by
  unfold variationG
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_const_mul]
  refine integral_mono_ae
    (integrable_continuous_mul_compactSupport (continuous_evenCoshKernel_right z)
      (HasCompactSupport.of_support_subset_isCompact isCompact_Icc
        (subset_tsupport η |>.trans hsupp)) hη_int).norm
    (hη_int.abs.const_mul (Real.exp (b * |w.re|))) ?_
  filter_upwards with r
  by_cases hr : r ∈ tsupport η
  · have hrb : |r| ≤ b := abs_le.mpr (hsupp hr)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, evenCoshKernel_of_sq_eq hw r]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have hcosh : Complex.cosh (w * (r : ℂ)) =
        (Complex.exp (w * (r : ℂ)) + Complex.exp (-(w * (r : ℂ)))) / 2 := by
      rw [Complex.cosh]
    rw [hcosh, norm_div, Complex.norm_ofNat]
    have hexp1 : ‖Complex.exp (w * (r : ℂ))‖ ≤ Real.exp (b * |w.re|) := by
      rw [Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      have hre : (w * (r : ℂ)).re = w.re * r := by simp [Complex.mul_re]
      rw [hre]
      calc w.re * r ≤ |w.re * r| := le_abs_self _
        _ = |w.re| * |r| := abs_mul _ _
        _ ≤ |w.re| * b := mul_le_mul_of_nonneg_left hrb (abs_nonneg _)
        _ = b * |w.re| := mul_comm _ _
    have hexp2 : ‖Complex.exp (-(w * (r : ℂ)))‖ ≤ Real.exp (b * |w.re|) := by
      rw [Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      have hre : (-(w * (r : ℂ))).re = -(w.re * r) := by simp [Complex.mul_re]
      rw [hre]
      calc -(w.re * r) ≤ |-(w.re * r)| := le_abs_self _
        _ = |w.re| * |r| := by rw [abs_neg, abs_mul]
        _ ≤ |w.re| * b := mul_le_mul_of_nonneg_left hrb (abs_nonneg _)
        _ = b * |w.re| := mul_comm _ _
    have htri := (norm_add_le (Complex.exp (w * (r : ℂ))) (Complex.exp (-(w * (r : ℂ))))).trans
      (add_le_add hexp1 hexp2)
    linarith
  · have h0 : η r = 0 := image_eq_zero_of_notMem_tsupport hr
    simp [h0]

/-- Exponential-type Paley–Wiener bound `‖F_η(z)‖ ≤ b e^{b |Re w|} ∫ |η|` when `supp η ⊆ [-b, b]`
(`b ≥ 0`) and `w² = 1 - z`, using `sinh(w r) / w = ∫_0^r cosh(w τ) dτ` (Lemma 2.1). -/
theorem norm_variationF_le_exp {η : ℝ → ℝ} {b : ℝ} (_hb : 0 ≤ b)
    (hsupp : tsupport η ⊆ Set.Icc (-b) b) (hη_int : Integrable η)
    {z w : ℂ} (hw : w ^ 2 = 1 - z) :
    ‖variationF η z‖ ≤ (b * Real.exp (b * |w.re|)) * ∫ r : ℝ, |η r| := by
  unfold variationF
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_const_mul]
  refine integral_mono_ae
    (integrable_continuous_mul_compactSupport (continuous_evenSinhDivKernel_right z)
      (HasCompactSupport.of_support_subset_isCompact isCompact_Icc
        (subset_tsupport η |>.trans hsupp)) hη_int).norm
    (hη_int.abs.const_mul (b * Real.exp (b * |w.re|))) ?_
  filter_upwards with r
  by_cases hr : r ∈ tsupport η
  · have hrb : |r| ≤ b := abs_le.mpr (hsupp hr)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, evenSinhDivKernel_of_sq_eq hw r]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have htau_bound : ∀ τ ∈ Set.uIoc (0 : ℝ) r,
        ‖Complex.cosh (w * (τ : ℂ))‖ ≤ Real.exp (b * |w.re|) := by
      intro τ hτ
      have hτ_abs : |τ| ≤ b := by
        rcases le_total 0 r with hr0 | hr0
        · rw [Set.uIoc_of_le hr0] at hτ
          rw [abs_of_pos hτ.1]
          exact hτ.2.trans ((le_abs_self r).trans hrb)
        · rw [Set.uIoc_of_ge hr0] at hτ
          rw [abs_of_nonpos hτ.2]
          have h1 : -r ≤ |r| := neg_le_abs r
          linarith [hτ.1]
      rw [Complex.cosh, norm_div, Complex.norm_ofNat]
      have hexp1 : ‖Complex.exp (w * (τ : ℂ))‖ ≤ Real.exp (b * |w.re|) := by
        rw [Complex.norm_exp]
        apply Real.exp_le_exp.mpr
        have hre : (w * (τ : ℂ)).re = w.re * τ := by simp [Complex.mul_re]
        rw [hre]
        calc w.re * τ ≤ |w.re * τ| := le_abs_self _
          _ = |w.re| * |τ| := abs_mul _ _
          _ ≤ |w.re| * b := mul_le_mul_of_nonneg_left hτ_abs (abs_nonneg _)
          _ = b * |w.re| := mul_comm _ _
      have hexp2 : ‖Complex.exp (-(w * (τ : ℂ)))‖ ≤ Real.exp (b * |w.re|) := by
        rw [Complex.norm_exp]
        apply Real.exp_le_exp.mpr
        have hre : (-(w * (τ : ℂ))).re = -(w.re * τ) := by simp [Complex.mul_re]
        rw [hre]
        calc -(w.re * τ) ≤ |-(w.re * τ)| := le_abs_self _
          _ = |w.re| * |τ| := by rw [abs_neg, abs_mul]
          _ ≤ |w.re| * b := mul_le_mul_of_nonneg_left hτ_abs (abs_nonneg _)
          _ = b * |w.re| := mul_comm _ _
      have htri := (norm_add_le (Complex.exp (w * (τ : ℂ))) (Complex.exp (-(w * (τ : ℂ))))).trans
        (add_le_add hexp1 hexp2)
      linarith
    have hint_norm := intervalIntegral.norm_integral_le_of_norm_le_const htau_bound
    rw [sub_zero] at hint_norm
    calc ‖∫ τ in (0 : ℝ)..r, Complex.cosh (w * (τ : ℂ))‖
        ≤ Real.exp (b * |w.re|) * |r| := hint_norm
      _ ≤ Real.exp (b * |w.re|) * b :=
          mul_le_mul_of_nonneg_left hrb (Real.exp_pos _).le
      _ = b * Real.exp (b * |w.re|) := mul_comm _ _
  · have h0 : η r = 0 := image_eq_zero_of_notMem_tsupport hr
    simp [h0]

/-! ## 4. Distribution kernel `K_ν`, convolution pairing `⟪K_ν, f * η⟫ = 0`, and reflected convolution -/

/-- Real-line convolution `(f * η)(u) = ∫_{ℝ} f(r) η(u - r) dr`. -/
def lineConv (f η : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∫ r : ℝ, f r * η (u - r)

/-- Real-line reflection `f̌(s) = f(-s)`. -/
def lineReflect (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  f (-s)

/-- Real cosine transform `∫_{ℝ} cos(k u) φ(u) du` on compactly supported test functions. -/
def cosineTransform (φ : ℝ → ℝ) (k : ℝ) : ℝ :=
  ∫ u : ℝ, Real.cos (k * u) * φ u

/-- Smooth low-frequency component `∫_0^1 t (1 - t²)^ν e^{-t u} dt` of `K_ν(u)` (`\eqref{eq:kernel}`). -/
def kernelLow (ν : ℝ) (u : ℝ) : ℝ :=
  ∫ t in Set.Ioo (0 : ℝ) 1, t * (1 - t ^ 2) ^ ν * Real.exp (-t * u)

/-- Pairing `⟪K_ν, φ⟫` of the kernel distribution `K_ν` (`\eqref{eq:kernel}`, §2 lines 235–240)
with a smooth compactly supported test function `φ`, taking the cosine transform first in the
high-frequency integral. -/
def kernelPairing (ν : ℝ) (φ : ℝ → ℝ) : ℝ :=
  (∫ k in Set.Ioi (0 : ℝ), k * (1 + k ^ 2) ^ ν * cosineTransform φ k) +
    ∫ u : ℝ, kernelLow ν u * φ u

private lemma compactSupport_conv_domination {f η : ℝ → ℝ}
    (hf_supp : HasCompactSupport f) (hf_int : Integrable f)
    (hη_supp : HasCompactSupport η) (hη_cont : Continuous η) :
    ∃ (B M : ℝ), 0 ≤ B ∧ 0 ≤ M ∧
      (∀ x : ℝ, |η x| ≤ M) ∧
      (∀ r u : ℝ, u ∉ Set.Icc (-B) B → f r * η (u - r) = 0) ∧
      Integrable (Function.uncurry fun r u : ℝ => f r * η (u - r))
        ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
  obtain ⟨Rf, hRf⟩ := Metric.isBounded_iff_subset_closedBall (0 : ℝ) |>.mp hf_supp.isBounded
  obtain ⟨Rη, hRη⟩ := Metric.isBounded_iff_subset_closedBall (0 : ℝ) |>.mp hη_supp.isBounded
  obtain ⟨C, hC⟩ := hη_supp.isCompact.exists_bound_of_continuousOn hη_cont.continuousOn
  set Bf : ℝ := max Rf 0
  set Bη : ℝ := max Rη 0
  set B : ℝ := Bf + Bη
  set M : ℝ := max C 0
  have hB0 : 0 ≤ B := add_nonneg (le_max_right _ _) (le_max_right _ _)
  have hM0 : 0 ≤ M := le_max_right _ _
  have hη_bound : ∀ x : ℝ, |η x| ≤ M := by
    intro x
    by_cases hx : x ∈ tsupport η
    · rw [← Real.norm_eq_abs]
      exact (hC x hx).trans (le_max_left C 0)
    · simp [image_eq_zero_of_notMem_tsupport hx, hM0]
  have hsupp_zero : ∀ r u : ℝ, u ∉ Set.Icc (-B) B → f r * η (u - r) = 0 := by
    intro r u hu
    by_cases hfr : r ∈ tsupport f
    · by_cases hηu : u - r ∈ tsupport η
      · exfalso
        have h1 : |r| ≤ Bf := by
          have := hRf hfr
          simp only [Metric.mem_closedBall, dist_zero_right] at this
          exact this.trans (le_max_left Rf 0)
        have h2 : |u - r| ≤ Bη := by
          have := hRη hηu
          simp only [Metric.mem_closedBall, dist_zero_right] at this
          exact this.trans (le_max_left Rη 0)
        have h3 : |u| ≤ B := by
          calc |u| = |r + (u - r)| := by ring_nf
            _ ≤ |r| + |u - r| := abs_add_le _ _
            _ ≤ Bf + Bη := add_le_add h1 h2
        exact hu (abs_le.mp h3)
      · simp [image_eq_zero_of_notMem_tsupport hηu]
    · simp [image_eq_zero_of_notMem_tsupport hfr]
  have hind_int : Integrable ((Set.Icc (-B) B).indicator fun _ : ℝ => (1 : ℝ)) := by
    rw [integrable_indicator_iff measurableSet_Icc]
    exact integrableOn_const measure_Icc_lt_top.ne
  have hprod_int : Integrable (Function.uncurry fun r u : ℝ => f r * η (u - r))
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    have hdom := (hf_int.norm.const_mul M).mul_prod hind_int
    have hmeas : AEStronglyMeasurable (Function.uncurry fun r u : ℝ => f r * η (u - r))
        ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
      have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ => f p.1) (volume.prod volume) :=
        hf_int.aestronglyMeasurable.comp_fst
      have h2 : AEStronglyMeasurable (fun p : ℝ × ℝ => η (p.2 - p.1)) (volume.prod volume) :=
        (hη_cont.comp (continuous_snd.sub continuous_fst)).aestronglyMeasurable
      exact h1.mul h2
    refine hdom.mono' hmeas ?_
    filter_upwards with ⟨r, u⟩
    dsimp only [Function.uncurry]
    by_cases hu : u ∈ Set.Icc (-B) B
    · simp only [Set.indicator_of_mem hu, mul_one, Real.norm_eq_abs, abs_mul]
      calc |f r| * |η (u - r)| ≤ |f r| * M :=
            mul_le_mul_of_nonneg_left (hη_bound (u - r)) (abs_nonneg _)
        _ = M * |f r| := mul_comm _ _
    · simp only [hsupp_zero r u hu, Set.indicator_of_notMem hu, norm_zero, mul_zero]
      positivity
  exact ⟨B, M, hB0, hM0, hη_bound, hsupp_zero, hprod_int⟩

/-- Cosine transform of a convolution: `∫ cos(k u) (f * η)(u) du = Re(P_f(i k) P_η(i k))`. -/
theorem cosineTransform_lineConv {f η : ℝ → ℝ}
    (hf_supp : HasCompactSupport f) (hf_int : Integrable f)
    (hη_supp : HasCompactSupport η) (hη_cont : Continuous η) (k : ℝ) :
    cosineTransform (lineConv f η) k =
      (laplaceProfile f (Complex.I * k) * laplaceProfile η (Complex.I * k)).re := by
  have hη_int : Integrable η := hη_cont.integrable_of_hasCompactSupport hη_supp
  obtain ⟨_, _, _, _, _, _, hprod⟩ :=
    compactSupport_conv_domination hf_supp hf_int hη_supp hη_cont
  have hcos_prod : Integrable (Function.uncurry fun r u : ℝ =>
      Real.cos (k * u) * (f r * η (u - r))) (volume.prod volume) := by
    have hmeas : AEStronglyMeasurable
        (Function.uncurry fun r u : ℝ => Real.cos (k * u) * (f r * η (u - r)))
        (volume.prod volume) :=
      ((Real.continuous_cos.comp (continuous_const.mul continuous_snd)).aestronglyMeasurable).mul
        hprod.aestronglyMeasurable
    refine hprod.norm.mono' hmeas ?_
    filter_upwards with ⟨r, u⟩
    dsimp only [Function.uncurry]
    simp only [Real.norm_eq_abs]
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)
  unfold cosineTransform lineConv
  have hpull : (∫ u : ℝ, Real.cos (k * u) * ∫ r : ℝ, f r * η (u - r)) =
      ∫ u : ℝ, ∫ r : ℝ, Real.cos (k * u) * (f r * η (u - r)) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    exact (integral_const_mul (Real.cos (k * u)) _).symm
  rw [hpull, ← MeasureTheory.integral_integral_swap hcos_prod]
  have hshift : ∀ r : ℝ,
      (∫ u : ℝ, Real.cos (k * u) * (f r * η (u - r))) =
        ∫ s : ℝ, Real.cos (k * (r + s)) * (f r * η s) := by
    intro r
    have htr := integral_add_left_eq_self
      (fun u : ℝ => Real.cos (k * u) * (f r * η (u - r))) (μ := volume) r
    simpa [add_sub_cancel_left] using htr.symm
  simp_rw [hshift]
  have hlap : ∀ g : ℝ → ℝ, Integrable g →
      (laplaceProfile g (Complex.I * k)).re = ∫ x : ℝ, Real.cos (k * x) * g x ∧
      (laplaceProfile g (Complex.I * k)).im = ∫ x : ℝ, Real.sin (k * x) * g x := by
    intro g hg
    have hexp_int : Integrable (fun x : ℝ =>
        Complex.exp ((Complex.I * (k : ℂ)) * (x : ℂ)) * (g x : ℂ)) := by
      have hmeas : AEStronglyMeasurable
          (fun x : ℝ => Complex.exp ((Complex.I * (k : ℂ)) * (x : ℂ)) * (g x : ℂ)) volume :=
        (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable.mul
          (Complex.continuous_ofReal.comp_aestronglyMeasurable hg.aestronglyMeasurable)
      refine hg.norm.mono' hmeas ?_
      filter_upwards with x
      rw [norm_mul, Complex.norm_real]
      have hnorm1 : ‖Complex.exp ((Complex.I * (k : ℂ)) * (x : ℂ))‖ = 1 := by
        have heq : (Complex.I * (k : ℂ)) * (x : ℂ) = ((k * x : ℝ) : ℂ) * Complex.I := by
          push_cast
          ring
        rw [heq]
        exact Complex.norm_exp_ofReal_mul_I (k * x)
      rw [hnorm1, one_mul]
    have hexp_re_im : ∀ x : ℝ,
        (Complex.exp ((Complex.I * (k : ℂ)) * (x : ℂ)) * (g x : ℂ)).re = Real.cos (k * x) * g x ∧
        (Complex.exp ((Complex.I * (k : ℂ)) * (x : ℂ)) * (g x : ℂ)).im = Real.sin (k * x) * g x := by
      intro x
      have heq : (Complex.I * (k : ℂ)) * (x : ℂ) = ((k * x : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [heq, Complex.exp_ofReal_mul_I]
      simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      constructor <;> ring
    constructor
    · unfold laplaceProfile
      change Complex.reCLM (∫ r : ℝ, Complex.exp ((Complex.I * (k : ℂ)) * (r : ℂ)) * (g r : ℂ)) = _
      rw [← Complex.reCLM.integral_comp_comm hexp_int]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x => (hexp_re_im x).1)
    · unfold laplaceProfile
      change Complex.imCLM (∫ r : ℝ, Complex.exp ((Complex.I * (k : ℂ)) * (r : ℂ)) * (g r : ℂ)) = _
      rw [← Complex.imCLM.integral_comp_comm hexp_int]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x => (hexp_re_im x).2)
  obtain ⟨hf_re, hf_im⟩ := hlap f hf_int
  obtain ⟨hη_re, hη_im⟩ := hlap η hη_int
  have hcos_int : ∀ g : ℝ → ℝ, Integrable g → Integrable (fun x : ℝ => Real.cos (k * x) * g x) := by
    intro g hg
    refine hg.norm.mono'
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.mul
        hg.aestronglyMeasurable) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)
  have hsin_int : ∀ g : ℝ → ℝ, Integrable g → Integrable (fun x : ℝ => Real.sin (k * x) * g x) := by
    intro g hg
    refine hg.norm.mono'
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.mul
        hg.aestronglyMeasurable) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)
  rw [Complex.mul_re, hf_re, hf_im, hη_re, hη_im]
  rw [← integral_mul_const, ← integral_mul_const,
    ← integral_sub ((hcos_int f hf_int).mul_const _) ((hsin_int f hf_int).mul_const _)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
  dsimp only
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_sub ((hcos_int η hη_int).const_mul _) ((hsin_int η hη_int).const_mul _)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  dsimp only
  rw [mul_add, Real.cos_add]
  ring

/-- Integrability of the low-frequency weight `t (1 - t²)^{m/2 - 1}` on `(0, 1)` for all `m ≥ 1`
(including `m = 1` where `ν = -1/2`). -/
theorem integrableOn_low_weight {m : ℕ} (hm : 1 ≤ m) :
    IntegrableOn (fun t : ℝ => t * (1 - t ^ 2) ^ ((m : ℝ) / 2 - 1)) (Set.Ioo 0 1) := by
  let f : ℝ → ℝ := fun t => Real.sqrt (1 - t ^ 2)
  let f' : ℝ → ℝ := fun t => -t / Real.sqrt (1 - t ^ 2)
  have himg : f '' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
    ext q
    simp only [Set.mem_image, Set.mem_Ioo, f]
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      refine ⟨Real.sqrt_pos.mpr (by nlinarith), ?_⟩
      calc Real.sqrt (1 - t ^ 2) < Real.sqrt 1 := Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith)
        _ = 1 := Real.sqrt_one
    · rintro ⟨hq0, hq1⟩
      have hsub : 0 < 1 - q ^ 2 := by nlinarith
      refine ⟨Real.sqrt (1 - q ^ 2), ⟨Real.sqrt_pos.mpr hsub, ?_⟩, ?_⟩
      · calc Real.sqrt (1 - q ^ 2) < Real.sqrt 1 := Real.sqrt_lt_sqrt hsub.le (by nlinarith)
          _ = 1 := Real.sqrt_one
      · rw [Real.sq_sqrt hsub.le, sub_sub_cancel, Real.sqrt_sq hq0.le]
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivWithinAt f (f' t) (Set.Ioo 0 1) t := by
    rintro t ⟨ht0, ht1⟩
    have hpos : 0 < 1 - t ^ 2 := by nlinarith
    have h1 : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-(2 * t)) t := by
      have hd := (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_pow 2 t)
      simpa using hd
    have h2 := h1.sqrt hpos.ne'
    have heq : -(2 * t) / (2 * Real.sqrt (1 - t ^ 2)) = f' t := by
      dsimp [f']
      ring
    rw [heq] at h2
    exact h2.hasDerivWithinAt
  have hinj : Set.InjOn f (Set.Ioo 0 1) := by
    rintro t₁ ⟨ht₁0, ht₁1⟩ t₂ ⟨ht₂0, ht₂1⟩ hfeq
    have hsq : (Real.sqrt (1 - t₁ ^ 2)) ^ 2 = (Real.sqrt (1 - t₂ ^ 2)) ^ 2 :=
      congrArg (· ^ 2) hfeq
    rw [Real.sq_sqrt (by nlinarith), Real.sq_sqrt (by nlinarith)] at hsq
    nlinarith
  have hq_int : IntegrableOn (fun q : ℝ => q ^ (m - 1)) (f '' Set.Ioo 0 1) := by
    rw [himg]
    exact (continuous_pow (m - 1)).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hpull := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hderiv hinj
    (fun q : ℝ => q ^ (m - 1))).mp hq_int
  refine hpull.congr_fun (fun t ht => ?_) measurableSet_Ioo
  dsimp only
  rcases ht with ⟨ht0, ht1⟩
  have hf_pos : 0 < f t := Real.sqrt_pos.mpr (by nlinarith)
  have hf_sq : (f t) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (by nlinarith)
  have habs : |f' t| = t / f t := by
    dsimp [f']
    rw [neg_div, abs_neg, abs_of_pos (div_pos ht0 hf_pos)]
  rw [smul_eq_mul, habs, jacobian_power_exponent hm hf_pos t, hf_sq]

/-- Low-frequency pairing identity:
`∫ kernelLow ν u * (f * η)(u) du = ∫_0^1 t (1 - t²)^ν P_f(-t) P_η(-t) dt`. -/
theorem integral_kernelLow_lineConv {m : ℕ} (hm : 1 ≤ m) {f η : ℝ → ℝ}
    (hf_supp : HasCompactSupport f) (hf_int : Integrable f)
    (hη_supp : HasCompactSupport η) (hη_cont : Continuous η) :
    (∫ u : ℝ, kernelLow ((m : ℝ) / 2 - 1) u * lineConv f η u) =
      ∫ t in Set.Ioo (0 : ℝ) 1,
        t * (1 - t ^ 2) ^ ((m : ℝ) / 2 - 1) *
          ((laplaceProfile f (-t)).re * (laplaceProfile η (-t)).re) := by
  set ν : ℝ := (m : ℝ) / 2 - 1
  have hη_int : Integrable η := hη_cont.integrable_of_hasCompactSupport hη_supp
  obtain ⟨B, _, hB0, _, _, hsupp_zero, hprod⟩ :=
    compactSupport_conv_domination hf_supp hf_int hη_supp hη_cont
  have hconv_int : Integrable (lineConv f η) := hprod.integral_prod_right
  have hconv_supp : ∀ u : ℝ, u ∉ Set.Icc (-B) B → lineConv f η u = 0 := by
    intro u hu
    unfold lineConv
    simp_rw [hsupp_zero _ u hu, integral_zero]
  have hw_int : IntegrableOn (fun t : ℝ => t * (1 - t ^ 2) ^ ν) (Set.Ioo 0 1) :=
    integrableOn_low_weight hm
  let μt : Measure ℝ := volume.restrict (Set.Ioo 0 1)
  have hprod_tu : Integrable (Function.uncurry fun t u : ℝ =>
      t * (1 - t ^ 2) ^ ν * Real.exp (-t * u) * lineConv f η u) (μt.prod volume) := by
    have hw_μt : Integrable (fun t : ℝ => |t * (1 - t ^ 2) ^ ν| * Real.exp B) μt :=
      (hw_int.norm).mul_const (Real.exp B)
    have hdom := hw_μt.mul_prod hconv_int.norm
    have hmeas : AEStronglyMeasurable (Function.uncurry fun t u : ℝ =>
        t * (1 - t ^ 2) ^ ν * Real.exp (-t * u) * lineConv f η u) (μt.prod volume) := by
      have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ => p.1 * (1 - p.1 ^ 2) ^ ν)
          (μt.prod volume) :=
        hw_int.aestronglyMeasurable.comp_fst
      have h2 : AEStronglyMeasurable (fun p : ℝ × ℝ => Real.exp (-p.1 * p.2)) (μt.prod volume) :=
        (Real.continuous_exp.comp (continuous_fst.neg.mul continuous_snd)).aestronglyMeasurable
      have h3 : AEStronglyMeasurable (fun p : ℝ × ℝ => lineConv f η p.2) (μt.prod volume) :=
        hconv_int.aestronglyMeasurable.comp_snd
      exact (h1.mul h2).mul h3
    refine hdom.mono' hmeas ?_
    have hae_t : ∀ᵐ p : ℝ × ℝ ∂(μt.prod volume), p.1 ∈ Set.Ioo (0 : ℝ) 1 :=
      (Measure.quasiMeasurePreserving_fst (μ := μt) (ν := volume)).tendsto_ae
        (ae_restrict_mem measurableSet_Ioo)
    filter_upwards [hae_t] with ⟨t, u⟩ ht
    rcases ht with ⟨ht0, ht1⟩
    dsimp only [Function.uncurry]
    by_cases hu : u ∈ Set.Icc (-B) B
    · have hexp_le : Real.exp (-t * u) ≤ Real.exp B := by
        apply Real.exp_le_exp.mpr
        have habs : |u| ≤ B := abs_le.mpr hu
        have h1 : -u ≤ |u| := neg_le_abs u
        nlinarith
      simp only [Real.norm_eq_abs]
      rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hexp_le (abs_nonneg _)) (abs_nonneg _)
    · rw [hconv_supp u hu, mul_zero, norm_zero]
      positivity
  unfold kernelLow
  have hpull : (∫ u : ℝ, (∫ t : ℝ, t * (1 - t ^ 2) ^ ν * Real.exp (-t * u) ∂μt) * lineConv f η u) =
      ∫ u : ℝ, ∫ t : ℝ, t * (1 - t ^ 2) ^ ν * Real.exp (-t * u) * lineConv f η u ∂μt := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    exact (integral_mul_const (lineConv f η u) _).symm
  change (∫ u : ℝ, (∫ t : ℝ, t * (1 - t ^ 2) ^ ν * Real.exp (-t * u) ∂μt) * lineConv f η u) = _
  rw [hpull, (MeasureTheory.integral_integral_swap hprod_tu).symm]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  have hfactor :
      (∫ u : ℝ, t * (1 - t ^ 2) ^ ν * Real.exp (-t * u) * lineConv f η u) =
        t * (1 - t ^ 2) ^ ν * ∫ u : ℝ, Real.exp (-t * u) * lineConv f η u := by
    simp_rw [mul_assoc (t * (1 - t ^ 2) ^ ν)]
    exact integral_const_mul _ _
  rw [hfactor]
  congr 1
  unfold lineConv
  have hexp_prod : Integrable (Function.uncurry fun r u : ℝ =>
      Real.exp (-t * u) * (f r * η (u - r))) (volume.prod volume) := by
    have hmeas : AEStronglyMeasurable
        (Function.uncurry fun r u : ℝ => Real.exp (-t * u) * (f r * η (u - r)))
        (volume.prod volume) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_snd)).aestronglyMeasurable.mul
        hprod.aestronglyMeasurable
    refine (hprod.norm.const_mul (Real.exp (|t| * B))).mono' hmeas ?_
    filter_upwards with ⟨r, u⟩
    dsimp only [Function.uncurry]
    by_cases hu : u ∈ Set.Icc (-B) B
    · have hexp_le : Real.exp (-t * u) ≤ Real.exp (|t| * B) := by
        apply Real.exp_le_exp.mpr
        calc -t * u ≤ |-t * u| := le_abs_self _
          _ = |t| * |u| := by rw [abs_mul, abs_neg]
          _ ≤ |t| * B := mul_le_mul_of_nonneg_left (abs_le.mpr hu) (abs_nonneg _)
      simp only [Real.norm_eq_abs]
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right hexp_le (abs_nonneg _)
    · rw [hsupp_zero r u hu, mul_zero, norm_zero]
      positivity
  have hpull2 : (∫ u : ℝ, Real.exp (-t * u) * ∫ r : ℝ, f r * η (u - r)) =
      ∫ u : ℝ, ∫ r : ℝ, Real.exp (-t * u) * (f r * η (u - r)) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    exact (integral_const_mul (Real.exp (-t * u)) _).symm
  rw [hpull2, ← MeasureTheory.integral_integral_swap hexp_prod]
  have hshift : ∀ r : ℝ,
      (∫ u : ℝ, Real.exp (-t * u) * (f r * η (u - r))) =
        (Real.exp (-t * r) * f r) * ∫ s : ℝ, Real.exp (-t * s) * η s := by
    intro r
    have htr := integral_add_left_eq_self
      (fun u : ℝ => Real.exp (-t * u) * (f r * η (u - r))) (μ := volume) r
    rw [← htr]
    have heq : (fun u : ℝ => Real.exp (-t * (r + u)) * (f r * η (r + u - r))) =
        fun s : ℝ => (Real.exp (-t * r) * f r) * (Real.exp (-t * s) * η s) := by
      ext s
      rw [add_sub_cancel_left, mul_add, Real.exp_add]
      ring
    rw [heq, integral_const_mul]
  simp_rw [hshift]
  rw [integral_mul_const]
  have hlap_real : ∀ g : ℝ → ℝ,
      (laplaceProfile g (-t)).re = ∫ x : ℝ, Real.exp (-t * x) * g x := by
    intro g
    unfold laplaceProfile
    have heq : (fun x : ℝ => Complex.exp ((-(t : ℂ)) * (x : ℂ)) * (g x : ℂ)) =
        fun x : ℝ => ((Real.exp (-t * x) * g x : ℝ) : ℂ) := by
      ext x
      have harg : (-(t : ℂ)) * (x : ℂ) = ((-t * x : ℝ) : ℂ) := by
        push_cast
        ring
      rw [harg, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
    rw [heq, integral_complex_ofReal, Complex.ofReal_re]
  rw [hlap_real f, hlap_real η]

/-- **Kernel convolution pairing identity** (§2, lines 235–241):
for compactly supported `f` and test function `η`, `⟪K_ν, f * η⟫` equals the polarized bilinear
RHS of `(2.1)` evaluated on `P_f` and `P_η`. -/
theorem kernelPairing_lineConv_eq_polarized_split {m : ℕ} (hm : 1 ≤ m) {f η : ℝ → ℝ}
    (hf_supp : HasCompactSupport f) (hf_int : Integrable f)
    (hη_supp : HasCompactSupport η) (hη_cont : Continuous η) :
    kernelPairing ((m : ℝ) / 2 - 1) (lineConv f η) =
      (∫ k in Set.Ioi (0 : ℝ),
        k * (1 + k ^ 2) ^ ((m : ℝ) / 2 - 1) *
          (laplaceProfile f (Complex.I * k) * laplaceProfile η (Complex.I * k)).re) +
      (∫ t in Set.Ioo (0 : ℝ) 1,
        t * (1 - t ^ 2) ^ ((m : ℝ) / 2 - 1) *
          ((laplaceProfile f (-t)).re * (laplaceProfile η (-t)).re)) := by
  unfold kernelPairing
  rw [integral_kernelLow_lineConv hm hf_supp hf_int hη_supp hη_cont]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun k _ => ?_
  rw [cosineTransform_lineConv hf_supp hf_int hη_supp hη_cont k]

/-- **Vanishing kernel pairing from vanishing spectral variation** (§2, lines 240–241):
if `(F, G)` is real on `ℝ`, admits the Paley–Wiener representation `combinedProfile F G = laplaceProfile f`,
and has vanishing spectral variation against the admissible variation `(variationF η, variationG η)`,
then `⟪K_ν, f * η⟫ = 0`. -/
theorem kernelPairing_lineConv_eq_zero_of_spectralVariation_eq_zero
    {m : ℕ} (hm : 1 ≤ m) {F G : ℂ → ℂ} {f η : ℝ → ℝ}
    (hF : ∀ s : ℝ, (F s).im = 0) (hG : ∀ s : ℝ, (G s).im = 0)
    (hPW : ∀ w : ℂ, combinedProfile F G w = laplaceProfile f w)
    (hf_supp : HasCompactSupport f) (hf_int : Integrable f)
    (hη_supp : HasCompactSupport η) (hη_cont : Continuous η)
    (hint : Integrable (fun ξ : Euc m =>
      (‖ξ‖ ^ 2 - 1) *
          (F (‖ξ‖ ^ 2 : ℂ) * starRingEnd ℂ (variationF η (‖ξ‖ ^ 2 : ℂ))).re +
        hemisphereSymbol 1 ξ *
          ((F (‖ξ‖ ^ 2 : ℂ) * starRingEnd ℂ (variationG η (‖ξ‖ ^ 2 : ℂ))).re +
           (variationF η (‖ξ‖ ^ 2 : ℂ) * starRingEnd ℂ (G (‖ξ‖ ^ 2 : ℂ))).re) -
        (G (‖ξ‖ ^ 2 : ℂ) * starRingEnd ℂ (variationG η (‖ξ‖ ^ 2 : ℂ))).re))
    (hstat : spectralVariation m F G (variationF η) (variationG η) = 0) :
    kernelPairing ((m : ℝ) / 2 - 1) (lineConv f η) = 0 := by
  have hη_int : Integrable η := hη_cont.integrable_of_hasCompactSupport hη_supp
  rw [kernelPairing_lineConv_eq_polarized_split hm hf_supp hf_int hη_supp hη_cont]
  have hrep := spectralVariation_representation hm hF hG
    (im_variationF_real η) (im_variationG_real η) hint
  rw [hstat, neg_zero, zero_div] at hrep
  simp_rw [← hPW, ← combinedProfile_variation hη_supp hη_int]
  exact hrep.symm

/-- **Reflected convolution identity** (`\eqref{eq:stationary}`, §2 lines 241–244):
for any bounded continuous kernel `K` (e.g., an Abel regularization of `K_ν`) and compactly
supported `f, η`, pairing `K` with `f * η` equals pairing `K * f̌` with `η`, where `f̌(s) = f(-s)`. -/
theorem integral_mul_lineConv_eq_conv_reflect {K f η : ℝ → ℝ}
    (hK_cont : Continuous K) {CK : ℝ} (hK_bound : ∀ u : ℝ, |K u| ≤ CK)
    (hf_supp : HasCompactSupport f) (hf_int : Integrable f)
    (hη_supp : HasCompactSupport η) (hη_cont : Continuous η) :
    (∫ u : ℝ, K u * lineConv f η u) =
      ∫ s : ℝ, lineConv K (lineReflect f) s * η s := by
  obtain ⟨_, _, _, _, _, _, hprod⟩ :=
    compactSupport_conv_domination hf_supp hf_int hη_supp hη_cont
  have hCK0 : 0 ≤ max CK 0 := le_max_right _ _
  have hK_prod : Integrable (Function.uncurry fun r u : ℝ =>
      K u * (f r * η (u - r))) (volume.prod volume) := by
    have hmeas : AEStronglyMeasurable
        (Function.uncurry fun r u : ℝ => K u * (f r * η (u - r))) (volume.prod volume) :=
      (hK_cont.comp continuous_snd).aestronglyMeasurable.mul hprod.aestronglyMeasurable
    refine (hprod.norm.const_mul (max CK 0)).mono' hmeas ?_
    filter_upwards with ⟨r, u⟩
    dsimp only [Function.uncurry]
    simp only [Real.norm_eq_abs]
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right ((hK_bound u).trans (le_max_left CK 0)) (abs_nonneg _)
  unfold lineConv lineReflect
  have hpull1 : (∫ u : ℝ, K u * ∫ r : ℝ, f r * η (u - r)) =
      ∫ u : ℝ, ∫ r : ℝ, K u * (f r * η (u - r)) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    exact (integral_const_mul (K u) _).symm
  rw [hpull1, ← MeasureTheory.integral_integral_swap hK_prod]
  have hshift : ∀ r : ℝ,
      (∫ u : ℝ, K u * (f r * η (u - r))) =
        ∫ s : ℝ, (K (r + s) * f r) * η s := by
    intro r
    have htr := integral_add_left_eq_self
      (fun u : ℝ => K u * (f r * η (u - r))) (μ := volume) r
    rw [← htr]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
    dsimp only
    rw [add_sub_cancel_left]
    ring
  simp_rw [hshift]
  have hK_prod2 : Integrable (Function.uncurry fun r s : ℝ =>
      (K (r + s) * f r) * η s) (volume.prod volume) := by
    have hη_int : Integrable η := hη_cont.integrable_of_hasCompactSupport hη_supp
    have hdom := (hf_int.norm.const_mul (max CK 0)).mul_prod hη_int.norm
    have hmeas : AEStronglyMeasurable
        (Function.uncurry fun r s : ℝ => (K (r + s) * f r) * η s) (volume.prod volume) :=
      (((hK_cont.comp (continuous_fst.add continuous_snd)).aestronglyMeasurable.mul
        hf_int.aestronglyMeasurable.comp_fst).mul
        (hη_cont.comp continuous_snd).aestronglyMeasurable)
    refine hdom.mono' hmeas ?_
    filter_upwards with ⟨r, s⟩
    dsimp only [Function.uncurry]
    simp only [Real.norm_eq_abs]
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((hK_bound (r + s)).trans (le_max_left CK 0)) (abs_nonneg _))
      (abs_nonneg _)
  rw [MeasureTheory.integral_integral_swap hK_prod2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  dsimp only
  rw [integral_mul_const]
  congr 1
  have h1 := integral_add_right_eq_self (fun u : ℝ => K u * f (-(s - u))) (μ := volume) s
  rw [← h1]
  refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
  have hneg : -(s - (r + s)) = r := by ring
  dsimp only
  rw [hneg]

end Stacks.Stationary
end
