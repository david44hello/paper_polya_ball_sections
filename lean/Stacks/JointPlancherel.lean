-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.Domains
public import Stacks.JointBound
public import Stacks.JointScore
public import Stacks.JointResolvent

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology Drum FourierTransform
open scoped ENNReal ContDiff BigOperators RealInnerProductSpace

namespace Stacks.Joint

/-! ## 1. Unitary Fourier transform of `1_B` and the functional `B_s(l)` -/

/-- Unitary Fourier transform `(2π)^{-q/2} ∫_B exp(-i ⟪ξ, x⟫) dx` of `1_B` with phase `-ξ · x`,
matching Section B3–B4 of the paper. -/
def unitaryFourierIndicator {q : ℕ} (B : Set (Euc q)) (ξ : Euc q) : ℂ :=
  (((2 * Real.pi) ^ (-(q : ℝ) / 2) : ℝ) : ℂ) *
    ∫ x in B, Complex.exp (- (⟪ξ, x⟫ : ℂ) * Complex.I)

/-- The free-resolvent Fourier functional
`B_s(l) = ∫_{ℝ^q} (s l² |ξ|² / (1 + s l² |ξ|²)) |1̂_B(ξ)|² dξ` of Lemma B4.1. -/
def freeResolventFourier {q : ℕ} (B : Set (Euc q)) (s l : ℝ) : ℝ :=
  ∫ ξ : Euc q, (s * l ^ 2 * ‖ξ‖ ^ 2 / (1 + s * l ^ 2 * ‖ξ‖ ^ 2)) *
    ‖unitaryFourierIndicator B ξ‖ ^ 2

/-- Complex-valued indicator `1_B : ℝ^q → ℂ`. -/
def complexIndicator {q : ℕ} (B : Set (Euc q)) : Euc q → ℂ :=
  B.indicator (fun _ => (1 : ℂ))

theorem integrable_complexIndicator {q : ℕ} {B : Set (Euc q)}
    (hB_meas : MeasurableSet B) (hB_fin : volume B < ⊤) :
    Integrable (complexIndicator B) := by
  have h1 : IntegrableOn (fun _ : Euc q => (1 : ℂ)) B := by simp [hB_fin]
  exact h1.integrable_indicator hB_meas

theorem unitaryFourierIndicator_smul_two_pi {q : ℕ} {B : Set (Euc q)}
    (hB_meas : MeasurableSet B) (w : Euc q) :
    unitaryFourierIndicator B ((2 * Real.pi) • w) =
      (((2 * Real.pi) ^ (-(q : ℝ) / 2) : ℝ) : ℂ) * 𝓕 (complexIndicator B) w := by
  unfold unitaryFourierIndicator complexIndicator
  congr 1
  rw [Real.fourier_eq', ← integral_indicator hB_meas]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ B
  · simp only [indicator_of_mem hx, smul_eq_mul, mul_one, inner_smul_left, RCLike.conj_to_real,
      real_inner_comm w x]
    congr 1
    push_cast
    ring
  · simp [hx]

theorem freeResolventFourier_eq_mathlib_fourier {q : ℕ} {B : Set (Euc q)}
    (hB_meas : MeasurableSet B) (s l : ℝ) :
    freeResolventFourier B s l =
      ∫ w : Euc q,
        (4 * Real.pi ^ 2 * (s * l ^ 2) * ‖w‖ ^ 2 /
          (1 + 4 * Real.pi ^ 2 * (s * l ^ 2) * ‖w‖ ^ 2)) *
        ‖𝓕 (complexIndicator B) w‖ ^ 2 := by
  unfold freeResolventFourier
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hsub := Measure.integral_comp_smul (volume : Measure (Euc q))
    (fun ξ : Euc q => (s * l ^ 2 * ‖ξ‖ ^ 2 / (1 + s * l ^ 2 * ‖ξ‖ ^ 2)) *
      ‖unitaryFourierIndicator B ξ‖ ^ 2) (2 * Real.pi)
  rw [finrank_euclideanSpace_fin, smul_eq_mul,
    abs_of_pos (inv_pos.mpr (pow_pos h2pi_pos q))] at hsub
  have hmul : ∫ ξ : Euc q, (s * l ^ 2 * ‖ξ‖ ^ 2 / (1 + s * l ^ 2 * ‖ξ‖ ^ 2)) *
        ‖unitaryFourierIndicator B ξ‖ ^ 2 =
      (2 * Real.pi) ^ q * ∫ w : Euc q,
        (s * l ^ 2 * ‖(2 * Real.pi) • w‖ ^ 2 / (1 + s * l ^ 2 * ‖(2 * Real.pi) • w‖ ^ 2)) *
        ‖unitaryFourierIndicator B ((2 * Real.pi) • w)‖ ^ 2 := by
    rw [hsub, ← mul_assoc, mul_inv_cancel₀ (pow_pos h2pi_pos q).ne', one_mul]
  rw [hmul, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  dsimp only
  rw [unitaryFourierIndicator_smul_two_pi hB_meas w, norm_smul, Real.norm_of_nonneg h2pi_pos.le,
    Complex.norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg h2pi_pos.le _),
    mul_pow ((2 * Real.pi) ^ (-(q : ℝ) / 2)) ‖𝓕 (complexIndicator B) w‖ 2]
  have hpow_cancel : (2 * Real.pi) ^ q * (((2 * Real.pi) ^ (-(q : ℝ) / 2)) ^ 2) = 1 := by
    rw [← Real.rpow_natCast (2 * Real.pi) q, ← Real.rpow_natCast _ 2,
      ← Real.rpow_mul h2pi_pos.le, ← Real.rpow_add h2pi_pos]
    have hz : (q : ℝ) + -(q : ℝ) / 2 * ((2 : ℕ) : ℝ) = 0 := by push_cast; ring
    rw [hz, Real.rpow_zero]
  calc (2 * Real.pi) ^ q *
        ((s * l ^ 2 * ((2 * Real.pi) * ‖w‖) ^ 2 /
          (1 + s * l ^ 2 * ((2 * Real.pi) * ‖w‖) ^ 2)) *
        (((2 * Real.pi) ^ (-(q : ℝ) / 2)) ^ 2 * ‖𝓕 (complexIndicator B) w‖ ^ 2))
      = ((2 * Real.pi) ^ q * (((2 * Real.pi) ^ (-(q : ℝ) / 2)) ^ 2)) *
          ((4 * Real.pi ^ 2 * (s * l ^ 2) * ‖w‖ ^ 2 /
            (1 + 4 * Real.pi ^ 2 * (s * l ^ 2) * ‖w‖ ^ 2)) *
          ‖𝓕 (complexIndicator B) w‖ ^ 2) := by ring
    _ = (4 * Real.pi ^ 2 * (s * l ^ 2) * ‖w‖ ^ 2 /
          (1 + 4 * Real.pi ^ 2 * (s * l ^ 2) * ‖w‖ ^ 2)) *
        ‖𝓕 (complexIndicator B) w‖ ^ 2 := by rw [hpow_cancel, one_mul]

/-! ## 2. `L¹ ∩ L²` Plancherel for `1_B` and heat-resolvent Fourier identity -/

theorem plancherel_complexIndicator {q : ℕ} {B : Set (Euc q)}
    (hB_meas : MeasurableSet B) (hB_fin : volume B < ⊤) :
    Integrable (fun w : Euc q => ‖𝓕 (complexIndicator B) w‖ ^ 2) ∧
    ∫ w : Euc q, ‖𝓕 (complexIndicator B) w‖ ^ 2 = (volume B).toReal := by
  have hf1 : Integrable (complexIndicator B) := integrable_complexIndicator hB_meas hB_fin
  have hf2 : MemLp (complexIndicator B) 2 volume :=
    memLp_indicator_const 2 hB_meas.nullMeasurableSet (1 : ℂ) (Or.inr hB_fin.ne)
  let f_L2 : Lp ℂ 2 (volume : Measure (Euc q)) := hf2.toLp (complexIndicator B)
  let F_L2 : Lp ℂ 2 (volume : Measure (Euc q)) := 𝓕 f_L2
  -- Show `(F_L2 : Euc q → ℂ) =ᵐ[volume] 𝓕 (complexIndicator B)` via test against `C_c^∞`
  have hae_eq : (F_L2 : Euc q → ℂ) =ᵐ[volume] 𝓕 (complexIndicator B) := by
    have hF_cont : Continuous (𝓕 (complexIndicator B)) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (innerSL ℝ (E := Euc q)).continuous₂ hf1
    have hloc : LocallyIntegrable (fun w : Euc q => (F_L2 : Euc q → ℂ) w - 𝓕 (complexIndicator B) w)
        volume :=
      ((Lp.memLp F_L2).locallyIntegrable (by norm_num)).sub hF_cont.locallyIntegrable
    have hzero : (fun w : Euc q => (F_L2 : Euc q → ℂ) w - 𝓕 (complexIndicator B) w) =ᵐ[volume] 0 := by
      refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun g hg_smooth hg_cpt => ?_
      have hgC_cpt : HasCompactSupport (Complex.ofRealCLM ∘ g) := hg_cpt.comp_left rfl
      have hgC_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) (Complex.ofRealCLM ∘ g) :=
        Complex.ofRealCLM.contDiff.comp hg_smooth
      let gS : SchwartzMap (Euc q) ℂ := hgC_cpt.toSchwartzMap hgC_smooth
      have hint1 : Integrable (fun w : Euc q => g w • (F_L2 : Euc q → ℂ) w) := by
        obtain ⟨Mg0, hMg0⟩ := hg_cpt.exists_bound_of_continuousOn hg_smooth.continuous.continuousOn
        set Mg : ℝ := max Mg0 0
        have hFL2_loc : LocallyIntegrable (F_L2 : Euc q → ℂ) volume :=
          (Lp.memLp F_L2).locallyIntegrable (by norm_num)
        have hdom_K : Integrable
            ((tsupport g).indicator fun w : Euc q => Mg * ‖(F_L2 : Euc q → ℂ) w‖) :=
          IntegrableOn.integrable_indicator
            (((hFL2_loc.integrableOn_isCompact hg_cpt).norm).const_mul Mg)
            (isClosed_tsupport _).measurableSet
        refine hdom_K.mono'
          (hg_smooth.continuous.aestronglyMeasurable.smul (Lp.aestronglyMeasurable F_L2)) ?_
        filter_upwards with w
        by_cases hw : w ∈ tsupport g
        · rw [indicator_of_mem hw, norm_smul, Real.norm_eq_abs]
          have h0 : ‖g w‖ ≤ Mg0 := hMg0 w hw
          rw [Real.norm_eq_abs] at h0
          exact mul_le_mul_of_nonneg_right (h0.trans (le_max_left _ _)) (norm_nonneg _)
        · rw [indicator_of_notMem hw, image_eq_zero_of_notMem_tsupport hw, zero_smul, norm_zero]
      have hint2 : Integrable (fun w : Euc q => g w • 𝓕 (complexIndicator B) w) :=
        (hg_smooth.continuous.smul hF_cont).integrable_of_hasCompactSupport hg_cpt.smul_right
      have heq1 : ∫ w : Euc q, g w • (F_L2 : Euc q → ℂ) w =
          ∫ x : Euc q, 𝓕 (gS : Euc q → ℂ) x * complexIndicator B x := by
        have h1 : ∫ w : Euc q, g w • (F_L2 : Euc q → ℂ) w =
            (Lp.toTemperedDistribution F_L2) gS := by
          rw [Lp.toTemperedDistribution_apply]
          refine integral_congr_ae (ae_of_all _ fun w => ?_)
          dsimp only
          simp [gS, Complex.real_smul]
        have h2 : (Lp.toTemperedDistribution F_L2) gS =
            (Lp.toTemperedDistribution f_L2) (𝓕 gS) := by
          rw [← Lp.fourier_toTemperedDistribution_eq f_L2]
          rfl
        rw [h1, h2, Lp.toTemperedDistribution_apply]
        refine integral_congr_ae ?_
        filter_upwards [hf2.coeFn_toLp] with x hx
        rw [hx, SchwartzMap.fourier_coe]
        simp [smul_eq_mul]
      have heq2 : ∫ w : Euc q, g w • 𝓕 (complexIndicator B) w =
          ∫ x : Euc q, 𝓕 (gS : Euc q → ℂ) x * complexIndicator B x := by
        have hflip := VectorFourier.integral_fourierIntegral_smul_eq_flip
          (e := Real.fourierChar) (μ := volume) (ν := volume) (L := innerₗ (Euc q))
          Real.continuous_fourierChar continuous_inner hf1 gS.integrable
        have hLflip : (innerₗ (Euc q)).flip = innerₗ (Euc q) := by
          ext x y
          exact real_inner_comm x y
        rw [hLflip] at hflip
        change ∫ w : Euc q, (𝓕 (complexIndicator B) w) • (gS w) =
          ∫ x : Euc q, (complexIndicator B x) • (𝓕 (gS : Euc q → ℂ) x) at hflip
        have h1 : ∫ w : Euc q, g w • 𝓕 (complexIndicator B) w =
            ∫ w : Euc q, (𝓕 (complexIndicator B) w) • (gS w) := by
          refine integral_congr_ae (ae_of_all _ fun w => ?_)
          dsimp only
          simp [gS, Complex.real_smul, mul_comm]
        rw [h1, hflip]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        dsimp only
        simp [smul_eq_mul, mul_comm]
      have hsub_eq : (fun w : Euc q => g w • ((F_L2 : Euc q → ℂ) w - 𝓕 (complexIndicator B) w)) =
          fun w : Euc q => g w • (F_L2 : Euc q → ℂ) w - g w • 𝓕 (complexIndicator B) w := by
        ext w; exact smul_sub (g w) _ _
      rw [hsub_eq, integral_sub hint1 hint2, heq1, heq2, sub_self]
    filter_upwards [hzero] with w hw
    exact sub_eq_zero.mp hw
  have hsq_int_L2 : Integrable (fun w : Euc q => ‖(F_L2 : Euc q → ℂ) w‖ ^ 2) := by
    have hin := L2.integrable_inner (𝕜 := ℂ) F_L2 F_L2
    have hre := Complex.reCLM.integrable_comp hin
    refine hre.congr (ae_of_all _ fun w => ?_)
    dsimp only
    simp [← Complex.ofReal_pow]
  have hsq_int : Integrable (fun w : Euc q => ‖𝓕 (complexIndicator B) w‖ ^ 2) := by
    refine hsq_int_L2.congr ?_
    filter_upwards [hae_eq] with w hw
    rw [hw]
  refine ⟨hsq_int, ?_⟩
  have h_inner_eq : inner ℂ F_L2 F_L2 = inner ℂ f_L2 f_L2 := Lp.inner_fourier_eq f_L2 f_L2
  have hre_eq := congr_arg Complex.reCLM h_inner_eq
  rw [L2.inner_def, L2.inner_def,
    ← Complex.reCLM.integral_comp_comm (L2.integrable_inner F_L2 F_L2),
    ← Complex.reCLM.integral_comp_comm (L2.integrable_inner f_L2 f_L2)] at hre_eq
  have hlhs : ∫ w : Euc q, Complex.reCLM (inner ℂ ((F_L2 : Euc q → ℂ) w) ((F_L2 : Euc q → ℂ) w)) =
      ∫ w : Euc q, ‖𝓕 (complexIndicator B) w‖ ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [hae_eq] with w hw
    rw [hw]
    simp [← Complex.ofReal_pow]
  have hrhs : ∫ x : Euc q, Complex.reCLM (inner ℂ ((f_L2 : Euc q → ℂ) x) ((f_L2 : Euc q → ℂ) x)) =
      (volume B).toReal := by
    have h1 : ∫ x : Euc q, Complex.reCLM (inner ℂ ((f_L2 : Euc q → ℂ) x) ((f_L2 : Euc q → ℂ) x)) =
        ∫ x : Euc q, B.indicator (fun _ => (1 : ℝ)) x := by
      refine integral_congr_ae ?_
      filter_upwards [hf2.coeFn_toLp] with x hx
      rw [hx]
      unfold complexIndicator
      by_cases hmem : x ∈ B <;> simp [hmem]
    rw [h1, integral_indicator hB_meas]
    simp [Measure.real]
  rw [← hlhs, hre_eq, hrhs]

theorem fourier_exp_mul_norm_sq_eq_gaussKernel {q : ℕ} {α t : ℝ}
    (hα : 0 < α) (ht : 0 < t) (z : Euc q) :
    𝓕 (fun w : Euc q => Complex.exp (- (4 * Real.pi ^ 2 * α * t : ℂ) * (‖w‖ : ℂ) ^ 2)) z =
      (gaussKernel q α t z : ℂ) := by
  have hb : 0 < (4 * Real.pi ^ 2 * α * t : ℂ).re := by
    have hc : (4 * Real.pi ^ 2 * α * t : ℂ) = ((4 * Real.pi ^ 2 * α * t : ℝ) : ℂ) := by
      push_cast; ring
    rw [hc, Complex.ofReal_re]
    positivity
  rw [fourier_gaussian_innerProductSpace hb z, finrank_euclideanSpace_fin]
  unfold gaussKernel
  have hdiv1 : (Real.pi : ℂ) / (4 * (Real.pi : ℂ) ^ 2 * (α : ℂ) * (t : ℂ)) =
      (((4 * Real.pi * α * t)⁻¹ : ℝ) : ℂ) := by
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_pos.ne',
      Complex.ofReal_ne_zero.mpr hα.ne', Complex.ofReal_ne_zero.mpr ht.ne']
  have hdiv2 : - (Real.pi : ℂ) ^ 2 * (‖z‖ : ℂ) ^ 2 /
      (4 * (Real.pi : ℂ) ^ 2 * (α : ℂ) * (t : ℂ)) =
      ((- ‖z‖ ^ 2 / (4 * α * t) : ℝ) : ℂ) := by
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_pos.ne',
      Complex.ofReal_ne_zero.mpr hα.ne', Complex.ofReal_ne_zero.mpr ht.ne']
  rw [hdiv1, hdiv2, ← Complex.ofReal_exp]
  have hbase_pos : 0 < 4 * Real.pi * α * t := by positivity
  have hcpow : (((4 * Real.pi * α * t)⁻¹ : ℝ) : ℂ) ^ ((q : ℂ) / 2) =
      (((4 * Real.pi * α * t) ^ (-(q : ℝ) / 2) : ℝ) : ℂ) := by
    have h1 : (q : ℂ) / 2 = (((q : ℝ) / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [h1, ← Complex.ofReal_cpow (by positivity)]
    congr 1
    rw [Real.inv_rpow hbase_pos.le, ← Real.rpow_neg hbase_pos.le]
    ring_nf
  rw [hcpow, ← Complex.ofReal_mul]

/-- Heat-semigroup Fourier identity:
for `α, t > 0`, `∫ exp(-4 π² α t ‖w‖²) ‖𝓕 1_B(w)‖² dw = ∫_{u ∈ B} w_t(u) du`. -/
theorem integral_exp_fourier_sq_eq_heatIndicator {q : ℕ} {B : Set (Euc q)} {α t : ℝ}
    (hα : 0 < α) (ht : 0 < t) (hB_meas : MeasurableSet B) (hB_fin : volume B < ⊤) :
    ∫ w : Euc q, Real.exp (- 4 * Real.pi ^ 2 * α * t * ‖w‖ ^ 2) *
        ‖𝓕 (complexIndicator B) w‖ ^ 2 =
      ∫ u in B, heatIndicator B α t u := by
  have hf1 : Integrable (complexIndicator B) := integrable_complexIndicator hB_meas hB_fin
  let eC : Euc q → ℂ := fun w =>
    Complex.exp (- (4 * Real.pi ^ 2 * α * t : ℂ) * (‖w‖ : ℂ) ^ 2)
  have heC_eq : ∀ w : Euc q, eC w =
      ((Real.exp (- 4 * Real.pi ^ 2 * α * t * ‖w‖ ^ 2) : ℝ) : ℂ) := by
    intro w
    simp only [eC, Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  have heC_int : Integrable eC := by
    have hr : Integrable (fun w : Euc q => Real.exp (-(4 * Real.pi ^ 2 * α * t) * ‖w‖ ^ 2)) := by
      -- Compare with `gaussKernel q ((16 * π^2 * α)⁻¹) t`
      let α' : ℝ := (16 * Real.pi ^ 2 * α * t ^ 2)⁻¹
      have hα' : 0 < α' := by positivity
      have hg' := (integrable_gaussKernel (q := q) hα' ht).const_mul
        ((4 * Real.pi * α' * t) ^ ((q : ℝ) / 2))
      refine hg'.congr (ae_of_all _ fun w => ?_)
      dsimp only
      unfold gaussKernel
      have hb' : 0 < 4 * Real.pi * α' * t := by positivity
      rw [← mul_assoc, ← Real.rpow_add hb',
        show (q : ℝ) / 2 + -(q : ℝ) / 2 = 0 by ring, Real.rpow_zero, one_mul]
      congr 1
      simp only [α']
      field_simp [Real.pi_pos.ne', hα.ne', ht.ne']
      ring
    have hc := Complex.ofRealCLM.integrable_comp hr
    refine hc.congr (ae_of_all _ fun w => ?_)
    dsimp only
    rw [heC_eq w]
    simp only [Complex.ofRealCLM_apply]
    congr 2
    ring
  let gC : Euc q → ℂ := fun w => eC w * 𝓕 (complexIndicator B) w
  have hgC_int : Integrable gC := by
    have hbd : ∀ w : Euc q, ‖𝓕 (complexIndicator B) w‖ ≤ ∫ x : Euc q, ‖complexIndicator B x‖ :=
      Real.norm_fourier_le_integral_norm _
    have hF_cont : Continuous (𝓕 (complexIndicator B)) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (innerSL ℝ (E := Euc q)).continuous₂ hf1
    refine (heC_int.norm.mul_const (∫ x : Euc q, ‖complexIndicator B x‖)).mono'
      (heC_int.aestronglyMeasurable.mul hF_cont.aestronglyMeasurable) ?_
    filter_upwards with w
    simp only [gC, Complex.norm_mul]
    exact mul_le_mul_of_nonneg_left (hbd w) (norm_nonneg _)
  -- Step 1: evaluate `𝓕⁻ gC u` via `VectorFourier.integral_bilin_fourierIntegral_eq_flip`
  have hinv_gC : ∀ u : Euc q, 𝓕⁻ gC u = ((heatIndicator B α t u : ℝ) : ℂ) := by
    intro u
    rw [Real.fourierInv_eq]
    have hrew1 : (fun w : Euc q => (Real.fourierChar ⟪w, u⟫) • gC w) =
        fun w : Euc q => (𝓕 (complexIndicator B) w) * ((Real.fourierChar ⟪w, u⟫) • eC w) := by
      ext w
      simp only [gC, Circle.smul_def, smul_eq_mul]
      ring
    simp_rw [hrew1]
    have hflip := VectorFourier.integral_bilin_fourierIntegral_eq_flip
      (e := Real.fourierChar) (μ := volume) (ν := volume) (L := innerₗ (Euc q))
      (ContinuousLinearMap.mul ℂ ℂ) Real.continuous_fourierChar continuous_inner hf1
      (by
        have hconv := (Real.fourierIntegral_convergent_iff (μ := volume) (f := eC) (-u)).mpr heC_int
        simpa only [inner_neg_right, neg_neg] using hconv)
    change ∫ w : Euc q, 𝓕 (complexIndicator B) w * ((Real.fourierChar ⟪w, u⟫) • eC w) =
      ∫ y : Euc q, complexIndicator B y *
        VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ (Euc q)).flip
          (fun w : Euc q => (Real.fourierChar ⟪w, u⟫) • eC w) y at hflip
    rw [hflip]
    have hinner_eval : ∀ y : Euc q,
        VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ (Euc q)).flip
          (fun w : Euc q => (Real.fourierChar ⟪w, u⟫) • eC w) y =
        (gaussKernel q α t (u - y) : ℂ) := by
      intro y
      have hcongr_w : VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ (Euc q)).flip
          (fun w : Euc q => (Real.fourierChar ⟪w, u⟫) • eC w) y =
          𝓕 eC (y - u) := by
        unfold VectorFourier.fourierIntegral
        rw [Real.fourier_eq]
        refine integral_congr_ae (ae_of_all _ fun w => ?_)
        dsimp only
        rw [← mul_smul, ← AddChar.map_add_eq_mul]
        congr 2
        change - ⟪y, w⟫ + ⟪w, u⟫ = - ⟪w, y - u⟫
        rw [real_inner_comm w y, inner_sub_right]
        ring
      rw [hcongr_w, fourier_exp_mul_norm_sq_eq_gaussKernel hα ht (y - u)]
      have hsymm : gaussKernel q α t (y - u) = gaussKernel q α t (u - y) := by
        rw [← neg_sub u y, gaussKernel_neg]
      rw [hsymm]
    simp_rw [hinner_eval]
    unfold complexIndicator heatIndicator
    have hint_ind : Integrable (B.indicator fun y : Euc q => gaussKernel q α t (u - y)) :=
      IntegrableOn.integrable_indicator (integrableOn_gaussKernel_sub hα ht u) hB_meas
    rw [← integral_indicator hB_meas]
    change _ = Complex.ofRealCLM (∫ y : Euc q, B.indicator (fun y => gaussKernel q α t (u - y)) y)
    rw [← Complex.ofRealCLM.integral_comp_comm hint_ind]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only
    by_cases hy : y ∈ B <;> simp [hy]
  -- Step 2: apply `VectorFourier.integral_sesq_fourierIntegral_eq_neg_flip` with `innerSL ℂ`
  have hsesq := VectorFourier.integral_sesq_fourierIntegral_eq_neg_flip
    (e := Real.fourierChar) (μ := volume) (ν := volume) (L := innerₗ (Euc q))
    (innerSL ℂ (E := ℂ)) Real.continuous_fourierChar continuous_inner hf1 hgC_int
  have hre_sesq := congr_arg Complex.reCLM hsesq
  have hlhs : Complex.reCLM (∫ w : Euc q,
      (innerSL ℂ (E := ℂ)) (𝓕 (complexIndicator B) w) (gC w)) =
      ∫ w : Euc q, Real.exp (- 4 * Real.pi ^ 2 * α * t * ‖w‖ ^ 2) *
        ‖𝓕 (complexIndicator B) w‖ ^ 2 := by
    have hint_w : Integrable (fun w : Euc q =>
        (innerSL ℂ (E := ℂ)) (𝓕 (complexIndicator B) w) (gC w)) := by
      have hbd : ∀ w : Euc q, ‖𝓕 (complexIndicator B) w‖ ≤ ∫ x : Euc q, ‖complexIndicator B x‖ :=
        Real.norm_fourier_le_integral_norm _
      have hF_cont : Continuous (𝓕 (complexIndicator B)) :=
        VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
          (innerSL ℝ (E := Euc q)).continuous₂ hf1
      refine (hgC_int.norm.const_mul (∫ x : Euc q, ‖complexIndicator B x‖)).mono'
        (hF_cont.aestronglyMeasurable.inner hgC_int.aestronglyMeasurable) ?_
      filter_upwards with w
      simp only [innerSL_apply_apply]
      exact (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hbd w) (norm_nonneg _))
    rw [← Complex.reCLM.integral_comp_comm hint_w]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    dsimp only
    set r : ℝ := Real.exp (- 4 * Real.pi ^ 2 * α * t * ‖w‖ ^ 2)
    have hsm : gC w = (r : ℂ) • 𝓕 (complexIndicator B) w := by
      simp [gC, heC_eq w, r]
    rw [innerSL_apply_apply, hsm, inner_smul_right]
    simp [← Complex.ofReal_pow]
  have hrhs : Complex.reCLM (∫ u : Euc q,
      (innerSL ℂ (E := ℂ)) (complexIndicator B u)
        (VectorFourier.fourierIntegral Real.fourierChar volume (-(innerₗ (Euc q)).flip) gC u)) =
      ∫ u in B, heatIndicator B α t u := by
    have hneg_flip : ∀ u : Euc q,
        VectorFourier.fourierIntegral Real.fourierChar volume (-(innerₗ (Euc q)).flip) gC u =
        𝓕⁻ gC u := by
      intro u
      unfold VectorFourier.fourierIntegral
      rw [Real.fourierInv_eq]
      refine integral_congr_ae (ae_of_all _ fun w => ?_)
      dsimp only
      congr 2
      change - (-(innerₗ (Euc q)).flip w u) = ⟪w, u⟫
      simp [real_inner_comm u w]
    simp_rw [hneg_flip, hinv_gC]
    have hint_u : Integrable (fun u : Euc q =>
        (innerSL ℂ (E := ℂ)) (complexIndicator B u) ((heatIndicator B α t u : ℝ) : ℂ)) := by
      refine hf1.norm.mono' ?_ ?_
      · refine hf1.aestronglyMeasurable.inner ?_
        have hc : Continuous (heatIndicator B α t) :=
          (fun u => (hasFDerivAt_heatIndicator hα ht hB_fin u).differentiableAt) |>
            Differentiable.continuous
        exact (Complex.continuous_ofReal.comp hc).aestronglyMeasurable
      · filter_upwards with u
        simp only [innerSL_apply_apply]
        calc ‖inner ℂ (complexIndicator B u) ((heatIndicator B α t u : ℝ) : ℂ)‖
            ≤ ‖complexIndicator B u‖ * ‖((heatIndicator B α t u : ℝ) : ℂ)‖ :=
              norm_inner_le_norm _ _
          _ ≤ ‖complexIndicator B u‖ * 1 := by
              rw [Complex.norm_real,
                Real.norm_of_nonneg (heatIndicator_bounds hα ht hB_meas u).1]
              exact mul_le_mul_of_nonneg_left (heatIndicator_bounds hα ht hB_meas u).2
                (norm_nonneg _)
          _ = ‖complexIndicator B u‖ := mul_one _
    rw [← Complex.reCLM.integral_comp_comm hint_u, ← integral_indicator hB_meas]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    dsimp only
    unfold complexIndicator
    by_cases hu : u ∈ B <;> simp [hu]
  change Complex.reCLM (∫ w : Euc q, (innerSL ℂ (E := ℂ)) (𝓕 (complexIndicator B) w) (gC w)) = _
    at hre_sesq
  rw [← hlhs, hre_sesq, hrhs]

/-- Plancherel identity of Lemma B4.1:
`B_s(l) = ∫_B (1 - w)` for any measurable set `B ⊂ ℝ^q` of finite volume and `s, l > 0`. -/
theorem freeResolventFourier_eq_integral_one_sub {q : ℕ} {B : Set (Euc q)} {s l : ℝ}
    (hs : 0 < s) (hl : 0 < l) (hB_meas : MeasurableSet B) (hB_fin : volume B < ⊤) :
    IntegrableOn (fun u => 1 - freeResolvent B s l u) B ∧
    freeResolventFourier B s l = ∫ u in B, (1 - freeResolvent B s l u) := by
  set α : ℝ := s * l ^ 2
  have hα : 0 < α := by positivity
  obtain ⟨hF2_int, hF2_val⟩ := plancherel_complexIndicator hB_meas hB_fin
  have hw_cont : Continuous (freeResolvent B s l) :=
    (differentiable_freeResolvent hs hl hB_meas hB_fin).continuous
  have h1_intB : IntegrableOn (fun _ : Euc q => (1 : ℝ)) B := by simp [hB_fin]
  have hw_intB : IntegrableOn (freeResolvent B s l) B := by
    refine h1_intB.mono' hw_cont.aestronglyMeasurable ?_
    filter_upwards with u
    rw [Real.norm_of_nonneg (freeResolvent_bounds hs hl hB_meas u).1]
    exact (freeResolvent_bounds hs hl hB_meas u).2
  refine ⟨h1_intB.sub hw_intB, ?_⟩
  -- Integrate `integral_exp_fourier_sq_eq_heatIndicator` against `exp(-t)` over `t > 0`
  let μt : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let μB : Measure (Euc q) := volume.restrict B
  -- Left-hand Fubini on `(t, w) ∈ Ioi 0 × ℝ^q`
  let HL : ℝ × Euc q → ℝ := fun tw =>
    Real.exp (-tw.1) *
      (Real.exp (- 4 * Real.pi ^ 2 * α * tw.1 * ‖tw.2‖ ^ 2) * ‖𝓕 (complexIndicator B) tw.2‖ ^ 2)
  have hF_cont : Continuous (𝓕 (complexIndicator B)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ (E := Euc q)).continuous₂ (integrable_complexIndicator hB_meas hB_fin)
  have hHL_cont : Continuous HL := by
    unfold HL
    refine (Real.continuous_exp.comp continuous_fst.neg).mul ?_
    refine (Real.continuous_exp.comp ?_).mul (hF_cont.norm.pow 2 |>.comp continuous_snd)
    exact ((continuous_const.mul continuous_fst).mul (continuous_snd.norm.pow 2))
  have hHL_int : Integrable HL (μt.prod (volume : Measure (Euc q))) := by
    have hexp_t : Integrable (fun t : ℝ => Real.exp (-t)) μt := by
      have h0 := integrableOn_rpow_mul_exp_neg_rpow (by norm_num : (-1 : ℝ) < 0) zero_lt_one
      exact IntegrableOn.congr_fun h0 (fun t _ => by simp) measurableSet_Ioi
    refine (hexp_t.mul_prod hF2_int).mono' hHL_cont.aestronglyMeasurable ?_
    have hprod_eq : μt.prod (volume : Measure (Euc q)) =
        (volume : Measure (ℝ × Euc q)).restrict (Ioi (0 : ℝ) ×ˢ (univ : Set (Euc q))) := by
      simp only [μt]
      rw [Measure.volume_eq_prod, Measure.restrict_prod_eq_prod_univ]
    have hmem : ∀ᵐ tw ∂(μt.prod (volume : Measure (Euc q))), 0 < tw.1 := by
      rw [hprod_eq]
      filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)] with tw htw
      exact htw.1
    filter_upwards [hmem] with tw ht
    have hnn : 0 ≤ HL tw := by
      unfold HL
      positivity
    rw [Real.norm_of_nonneg hnn]
    unfold HL
    have hexp_le : Real.exp (- 4 * Real.pi ^ 2 * α * tw.1 * ‖tw.2‖ ^ 2) ≤ 1 := by
      rw [← Real.exp_zero]
      refine Real.exp_le_exp.mpr ?_
      have hpos : 0 ≤ 4 * Real.pi ^ 2 * α * tw.1 * ‖tw.2‖ ^ 2 := by positivity
      linarith
    calc Real.exp (-tw.1) *
          (Real.exp (- 4 * Real.pi ^ 2 * α * tw.1 * ‖tw.2‖ ^ 2) *
            ‖𝓕 (complexIndicator B) tw.2‖ ^ 2)
        ≤ Real.exp (-tw.1) * (1 * ‖𝓕 (complexIndicator B) tw.2‖ ^ 2) := by
          gcongr
      _ = Real.exp (-tw.1) * ‖𝓕 (complexIndicator B) tw.2‖ ^ 2 := by ring
  -- Right-hand Fubini on `(t, u) ∈ Ioi 0 × B`
  let HR : ℝ × Euc q → ℝ := fun tu => Real.exp (-tu.1) * heatIndicator B α tu.1 tu.2
  have hHR_aesm : AEStronglyMeasurable HR (μt.prod μB) := by
    let Ψ3 : (ℝ × Euc q) × Euc q → ℝ := fun tuy =>
      Real.exp (-tuy.1.1) * gaussKernel q α tuy.1.1 (tuy.1.2 - tuy.2)
    have hΨ3_cont : ContinuousOn Ψ3 ((Ioi (0 : ℝ) ×ˢ B) ×ˢ B) := by
      intro tuy ⟨⟨ht, _⟩, _⟩
      rw [mem_Ioi] at ht
      unfold Ψ3 gaussKernel
      refine ContinuousAt.continuousWithinAt ?_
      have hbase_ne : 4 * Real.pi * α * tuy.1.1 ≠ 0 := by positivity
      refine (Real.continuous_exp.continuousAt.comp
        (continuousAt_fst.comp continuousAt_fst).neg).mul ?_
      refine (ContinuousAt.rpow_const
        (continuousAt_const.mul (continuousAt_fst.comp continuousAt_fst))
        (Or.inl hbase_ne)).mul ?_
      refine Real.continuous_exp.continuousAt.comp ?_
      exact (((continuousAt_snd.comp continuousAt_fst).sub continuousAt_snd).norm.pow 2
        |>.neg).div
        (continuousAt_const.mul (continuousAt_fst.comp continuousAt_fst)) (by positivity)
    have hΨ3_aesm : AEStronglyMeasurable Ψ3 ((μt.prod μB).prod μB) := by
      simp only [μt, μB]
      rw [Measure.prod_restrict, Measure.prod_restrict, ← Measure.volume_eq_prod,
        ← Measure.volume_eq_prod]
      exact hΨ3_cont.aestronglyMeasurable ((measurableSet_Ioi.prod hB_meas).prod hB_meas)
    refine hΨ3_aesm.integral_prod_right'.congr ?_
    have hmem : ∀ᵐ tu ∂(μt.prod μB), tu ∈ Ioi (0 : ℝ) ×ˢ B := by
      simp only [μt, μB]; rw [Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_Ioi.prod hB_meas)
    filter_upwards [hmem] with tu _
    simp only [Ψ3, HR, heatIndicator, integral_const_mul, μB]
  have hHR_int : Integrable HR (μt.prod μB) := by
    have hexp_t : Integrable (fun t : ℝ => Real.exp (-t)) μt := by
      have h0 := integrableOn_rpow_mul_exp_neg_rpow (by norm_num : (-1 : ℝ) < 0) zero_lt_one
      exact IntegrableOn.congr_fun h0 (fun t _ => by simp) measurableSet_Ioi
    refine (hexp_t.mul_prod h1_intB).mono' hHR_aesm ?_
    have hmem : ∀ᵐ tu ∂(μt.prod μB), tu ∈ Ioi (0 : ℝ) ×ˢ B := by
      simp only [μt, μB]; rw [Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_Ioi.prod hB_meas)
    filter_upwards [hmem] with tu ⟨ht, _⟩
    rw [mem_Ioi] at ht
    obtain ⟨hh0, hh1⟩ := heatIndicator_bounds hα ht hB_meas tu.2
    unfold HR
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hh0)]
    calc Real.exp (-tu.1) * heatIndicator B α tu.1 tu.2
        ≤ Real.exp (-tu.1) * 1 := mul_le_mul_of_nonneg_left hh1 (Real.exp_pos _).le
      _ = Real.exp (-tu.1) * 1 := rfl
  -- Equate `∫ w, (1 + 4 π² α ‖w‖²)⁻¹ * ‖𝓕 1_B w‖²` and `∫ u in B, freeResolvent B s l u`
  have hres_w_int : Integrable (fun w : Euc q =>
      (1 / (1 + 4 * Real.pi ^ 2 * α * ‖w‖ ^ 2)) * ‖𝓕 (complexIndicator B) w‖ ^ 2) := by
    refine hF2_int.mono' ?_ ?_
    · refine (Continuous.aestronglyMeasurable ?_)
      refine (continuous_const.div ?_ (fun w => by positivity)).mul (hF_cont.norm.pow 2)
      exact continuous_const.add (continuous_const.mul (continuous_norm.pow 2))
    · filter_upwards with w
      have hden : 1 ≤ 1 + 4 * Real.pi ^ 2 * α * ‖w‖ ^ 2 := by
        have hpos : 0 ≤ 4 * Real.pi ^ 2 * α * ‖w‖ ^ 2 := by positivity
        linarith
      have hdiv_nn : 0 ≤ 1 / (1 + 4 * Real.pi ^ 2 * α * ‖w‖ ^ 2) := by positivity
      have hdiv_le : 1 / (1 + 4 * Real.pi ^ 2 * α * ‖w‖ ^ 2) ≤ 1 :=
        div_le_one_of_le₀ hden (by positivity)
      rw [Real.norm_of_nonneg (mul_nonneg hdiv_nn (sq_nonneg _))]
      calc (1 / (1 + 4 * Real.pi ^ 2 * α * ‖w‖ ^ 2)) * ‖𝓕 (complexIndicator B) w‖ ^ 2
          ≤ 1 * ‖𝓕 (complexIndicator B) w‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hdiv_le (sq_nonneg _)
        _ = ‖𝓕 (complexIndicator B) w‖ ^ 2 := one_mul _
  have h_res_fourier :
      ∫ w : Euc q, (1 / (1 + 4 * Real.pi ^ 2 * α * ‖w‖ ^ 2)) *
          ‖𝓕 (complexIndicator B) w‖ ^ 2 =
        ∫ u in B, freeResolvent B s l u := by
    have hl_eq : ∫ tw, HL tw ∂(μt.prod volume) =
        ∫ w : Euc q, (1 / (1 + 4 * Real.pi ^ 2 * α * ‖w‖ ^ 2)) *
          ‖𝓕 (complexIndicator B) w‖ ^ 2 := by
      rw [integral_prod_symm HL hHL_int]
      refine integral_congr_ae (ae_of_all _ fun w => ?_)
      dsimp only
      have hcongr_t : ∫ t in Ioi (0 : ℝ), HL (t, w) =
          ‖𝓕 (complexIndicator B) w‖ ^ 2 *
            ∫ t in Ioi (0 : ℝ),
              Real.exp (-(1 + 4 * Real.pi ^ 2 * α * ‖w‖ ^ 2) * t ^ (1 : ℝ)) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        rw [mem_Ioi] at ht
        unfold HL
        dsimp only
        rw [Real.rpow_one]
        have hexp_add : Real.exp (-t) * Real.exp (- 4 * Real.pi ^ 2 * α * t * ‖w‖ ^ 2) =
            Real.exp (-(1 + 4 * Real.pi ^ 2 * α * ‖w‖ ^ 2) * t) := by
          rw [← Real.exp_add]
          congr 1
          ring
        calc Real.exp (-t) *
              (Real.exp (- 4 * Real.pi ^ 2 * α * t * ‖w‖ ^ 2) *
                ‖𝓕 (complexIndicator B) w‖ ^ 2)
            = ‖𝓕 (complexIndicator B) w‖ ^ 2 *
                (Real.exp (-t) * Real.exp (- 4 * Real.pi ^ 2 * α * t * ‖w‖ ^ 2)) := by ring
          _ = ‖𝓕 (complexIndicator B) w‖ ^ 2 *
                Real.exp (-(1 + 4 * Real.pi ^ 2 * α * ‖w‖ ^ 2) * t) := by rw [hexp_add]
      change ∫ t in Ioi (0 : ℝ), HL (t, w) = _
      rw [hcongr_t,
        integral_exp_neg_mul_rpow zero_lt_one
          (by positivity : 0 < 1 + 4 * Real.pi ^ 2 * α * ‖w‖ ^ 2)]
      have hg2 : Real.Gamma (1 / (1 : ℝ) + 1) = 1 := by
        norm_num [Real.Gamma_two]
      rw [hg2, mul_one, show (-1 / (1 : ℝ)) = -(1 : ℝ) by norm_num,
        Real.rpow_neg_one]
      ring
    have hmid_eq : ∫ tw, HL tw ∂(μt.prod volume) = ∫ tu, HR tu ∂(μt.prod μB) := by
      rw [integral_prod HL hHL_int, integral_prod HR hHR_int]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      rw [mem_Ioi] at ht
      unfold HL HR
      dsimp only
      rw [integral_const_mul, integral_const_mul,
        integral_exp_fourier_sq_eq_heatIndicator hα ht hB_meas hB_fin]
    have hr_eq : ∫ tu, HR tu ∂(μt.prod μB) = ∫ u in B, freeResolvent B s l u := by
      rw [integral_prod_symm HR hHR_int]
      refine setIntegral_congr_fun hB_meas fun u _ => ?_
      exact (freeResolvent_eq_integral_heatIndicator hs hl hB_meas u).symm
    rw [← hl_eq, hmid_eq, hr_eq]
  -- Subtract `h_res_fourier` from `(volume B).toReal = ∫ w, ‖𝓕 1_B w‖²`
  rw [freeResolventFourier_eq_mathlib_fourier hB_meas s l]
  have hdiff_w : (fun w : Euc q =>
      (4 * Real.pi ^ 2 * (s * l ^ 2) * ‖w‖ ^ 2 /
        (1 + 4 * Real.pi ^ 2 * (s * l ^ 2) * ‖w‖ ^ 2)) *
      ‖𝓕 (complexIndicator B) w‖ ^ 2) =
      fun w : Euc q => ‖𝓕 (complexIndicator B) w‖ ^ 2 -
        (1 / (1 + 4 * Real.pi ^ 2 * α * ‖w‖ ^ 2)) * ‖𝓕 (complexIndicator B) w‖ ^ 2 := by
    ext w
    simp only [α]
    have hden : 1 + 4 * Real.pi ^ 2 * (s * l ^ 2) * ‖w‖ ^ 2 ≠ 0 := by positivity
    field_simp [hden]
    ring
  rw [hdiff_w, integral_sub hF2_int hres_w_int, hF2_val, h_res_fourier,
    integral_sub h1_intB hw_intB]
  simp [Measure.real]

end Stacks.Joint
end