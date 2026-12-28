-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.Domains
public import Stacks.JointBound

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology Drum
open scoped ENNReal ContDiff BigOperators RealInnerProductSpace

namespace Stacks.Joint

/-! ## 1. Mixing the conditional score density and evaluating the score positive-part integral -/

theorem scoreDensity_pos (h : ℝ) : 0 < scoreDensity h := by
  unfold scoreDensity
  have h1 : 0 < 1 + h ^ 2 := by positivity
  positivity

theorem scoreDensity_nonneg (h : ℝ) : 0 ≤ scoreDensity h :=
  (scoreDensity_pos h).le

theorem scoreDensity_neg (h : ℝ) : scoreDensity (-h) = scoreDensity h := by
  unfold scoreDensity
  ring_nf

theorem scoreDensity_eq_inv_sqrt (h : ℝ) :
    scoreDensity h = 1 / (2 * ((1 + h ^ 2) * Real.sqrt (1 + h ^ 2))) := by
  unfold scoreDensity
  have h1 : 0 < 1 + h ^ 2 := by positivity
  have hexp : ((3 : ℝ) / 2) = 1 + (1 : ℝ) / 2 := by norm_num
  rw [hexp, Real.rpow_add h1, Real.rpow_one, ← Real.sqrt_eq_rpow]

theorem integrableOn_exp_neg_mul_condScoreDensity (h : ℝ) :
    IntegrableOn (fun t : ℝ => Real.exp (-t) * condScoreDensity t h) (Ioi 0) := by
  have h1 : 0 < 1 + h ^ 2 := by positivity
  have h_base : IntegrableOn
      (fun t : ℝ => (Real.sqrt Real.pi)⁻¹ *
        (t ^ ((1 : ℝ) / 2) * Real.exp (-(1 + h ^ 2) * t ^ (1 : ℝ))))
      (Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num : (-1 : ℝ) < 1 / 2)
      zero_lt_one h1).const_mul (Real.sqrt Real.pi)⁻¹
  refine IntegrableOn.congr_fun h_base (fun t ht => ?_) measurableSet_Ioi
  rw [mem_Ioi] at ht
  unfold condScoreDensity
  rw [Real.sqrt_div ht.le, Real.sqrt_eq_rpow t, Real.rpow_one]
  have hexp : Real.exp (-t) * Real.exp (-t * h ^ 2) = Real.exp (-(1 + h ^ 2) * t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc (Real.sqrt Real.pi)⁻¹ * (t ^ ((1 : ℝ) / 2) * Real.exp (-(1 + h ^ 2) * t))
      = (t ^ ((1 : ℝ) / 2) / Real.sqrt Real.pi) * (Real.exp (-t) * Real.exp (-t * h ^ 2)) := by
        rw [hexp]
        ring
    _ = Real.exp (-t) * (t ^ ((1 : ℝ) / 2) / Real.sqrt Real.pi * Real.exp (-t * h ^ 2)) := by
        ring

/-- Mixing the conditional Gaussian score density `√(t / π) exp(-t h²)` against `exp(-t) dt`
gives the marginal score density `1 / (2 (1 + h²)^{3/2})`. -/
theorem integral_exp_neg_mul_condScoreDensity (h : ℝ) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-t) * condScoreDensity t h = scoreDensity h := by
  have h1 : 0 < 1 + h ^ 2 := by positivity
  have hcongr : ∫ t in Ioi (0 : ℝ), Real.exp (-t) * condScoreDensity t h =
      (Real.sqrt Real.pi)⁻¹ *
        ∫ t in Ioi (0 : ℝ), t ^ ((1 : ℝ) / 2) * Real.exp (-(1 + h ^ 2) * t ^ (1 : ℝ)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [mem_Ioi] at ht
    unfold condScoreDensity
    rw [Real.sqrt_div ht.le, Real.sqrt_eq_rpow t, Real.rpow_one]
    have hexp : Real.exp (-t) * Real.exp (-t * h ^ 2) = Real.exp (-(1 + h ^ 2) * t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc Real.exp (-t) * (t ^ ((1 : ℝ) / 2) / Real.sqrt Real.pi * Real.exp (-t * h ^ 2))
        = (Real.sqrt Real.pi)⁻¹ * (t ^ ((1 : ℝ) / 2) * (Real.exp (-t) * Real.exp (-t * h ^ 2))) := by
          ring
      _ = (Real.sqrt Real.pi)⁻¹ * (t ^ ((1 : ℝ) / 2) * Real.exp (-(1 + h ^ 2) * t)) := by
          rw [hexp]
  rw [hcongr, integral_rpow_mul_exp_neg_mul_rpow zero_lt_one (by norm_num : (-1 : ℝ) < 1 / 2) h1]
  have h32 : ((1 : ℝ) / 2 + 1) / 1 = (3 : ℝ) / 2 := by norm_num
  have hn32 : -((1 : ℝ) / 2 + 1) / 1 = -((3 : ℝ) / 2) := by norm_num
  rw [h32, hn32, Real.rpow_neg h1.le]
  have hgamma : Real.Gamma ((3 : ℝ) / 2) = (1 / 2) * Real.sqrt Real.pi := by
    have hsplit : ((3 : ℝ) / 2) = (1 : ℝ) / 2 + 1 := by norm_num
    rw [hsplit, Real.Gamma_add_one (by norm_num : ((1 : ℝ) / 2) ≠ 0), Real.Gamma_one_half_eq]
  rw [hgamma]
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  unfold scoreDensity
  field_simp [hpi_ne]

theorem continuous_scoreDensity : Continuous scoreDensity := by
  have h_eq : scoreDensity = fun h => 1 / (2 * ((1 + h ^ 2) * Real.sqrt (1 + h ^ 2))) := by
    ext h; exact scoreDensity_eq_inv_sqrt h
  rw [h_eq]
  refine continuous_const.div ?_ (fun h => by positivity)
  exact continuous_const.mul ((continuous_const.add (continuous_id.pow 2)).mul
    (Real.continuous_sqrt.comp (continuous_const.add (continuous_id.pow 2))))

/-- Algebraic antiderivative `(a h - b) / (2 √(1 + h²))` of `(a + b h) * scoreDensity h`. -/
def scoreAntideriv (a b h : ℝ) : ℝ :=
  (a * h - b) / (2 * Real.sqrt (1 + h ^ 2))

theorem hasDerivAt_scoreAntideriv (a b h : ℝ) :
    HasDerivAt (scoreAntideriv a b) ((a + b * h) * scoreDensity h) h := by
  have hpos : 0 < 1 + h ^ 2 := by positivity
  have hsqrt_pos : 0 < Real.sqrt (1 + h ^ 2) := Real.sqrt_pos.mpr hpos
  have h1 : HasDerivAt (fun x : ℝ => a * x - b) a h := by
    simpa using ((hasDerivAt_id h).const_mul a).sub_const b
  have h2 : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * h) h := by
    convert (hasDerivAt_pow 2 h).const_add (1 : ℝ) using 1
    ring
  have h3 : HasDerivAt (fun x : ℝ => Real.sqrt (1 + x ^ 2))
      (2 * h / (2 * Real.sqrt (1 + h ^ 2))) h :=
    h2.sqrt hpos.ne'
  have h4 : HasDerivAt (fun x : ℝ => 2 * Real.sqrt (1 + x ^ 2))
      (2 * (2 * h / (2 * Real.sqrt (1 + h ^ 2)))) h :=
    h3.const_mul 2
  have h5 := h1.div h4 (by positivity : 2 * Real.sqrt (1 + h ^ 2) ≠ 0)
  have hfn : ((fun x : ℝ => a * x - b) / fun x : ℝ => 2 * Real.sqrt (1 + x ^ 2)) =
      scoreAntideriv a b := rfl
  rw [hfn] at h5
  convert h5 using 1
  rw [scoreDensity_eq_inv_sqrt]
  have hsq : (Real.sqrt (1 + h ^ 2)) ^ 2 = 1 + h ^ 2 :=
    Real.sq_sqrt hpos.le
  have hne : Real.sqrt (1 + h ^ 2) ≠ 0 := hsqrt_pos.ne'
  field_simp [hne, hpos.ne']
  rw [hsq]
  ring

theorem tendsto_scoreAntideriv_atTop (a b : ℝ) :
    Tendsto (scoreAntideriv a b) atTop (𝓝 (a / 2)) := by
  have hlim_num : Tendsto (fun h : ℝ => a - b * h⁻¹) atTop (𝓝 a) := by
    simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.const_mul b)
  have hlim_den : Tendsto (fun h : ℝ => 2 * Real.sqrt (h⁻¹ ^ 2 + 1)) atTop (𝓝 2) := by
    have h1 : Tendsto (fun h : ℝ => h⁻¹ ^ 2 + 1) atTop (𝓝 (0 ^ 2 + 1)) :=
      (tendsto_inv_atTop_zero.pow 2).add tendsto_const_nhds
    have h2 : Tendsto (fun h : ℝ => 2 * Real.sqrt (h⁻¹ ^ 2 + 1)) atTop
        (𝓝 (2 * Real.sqrt (0 ^ 2 + 1))) :=
      (Real.continuous_sqrt.continuousAt.tendsto.comp h1).const_mul 2
    simpa using h2
  have hlim : Tendsto (fun h : ℝ => (a - b * h⁻¹) / (2 * Real.sqrt (h⁻¹ ^ 2 + 1)))
      atTop (𝓝 (a / 2)) := hlim_num.div hlim_den two_ne_zero
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with h hh
  unfold scoreAntideriv
  have hsqrt : Real.sqrt (1 + h ^ 2) = h * Real.sqrt (h⁻¹ ^ 2 + 1) := by
    have hrew : 1 + h ^ 2 = h ^ 2 * (h⁻¹ ^ 2 + 1) := by
      field_simp [hh.ne']
    rw [hrew, Real.sqrt_mul (sq_nonneg h), Real.sqrt_sq hh.le]
  rw [hsqrt]
  field_simp [hh.ne']

theorem scoreAntideriv_neg (a b h : ℝ) :
    scoreAntideriv a b (-h) = - scoreAntideriv a (-b) h := by
  unfold scoreAntideriv
  have h1 : 1 + (-h) ^ 2 = 1 + h ^ 2 := by ring
  rw [h1]
  ring

theorem tendsto_scoreAntideriv_atBot (a b : ℝ) :
    Tendsto (scoreAntideriv a b) atBot (𝓝 (-a / 2)) := by
  have h1 : Tendsto (fun h : ℝ => - scoreAntideriv a (-b) (-h)) atBot (𝓝 (-(a / 2))) :=
    ((tendsto_scoreAntideriv_atTop a (-b)).comp tendsto_neg_atBot_atTop).neg
  have hfn : (fun h : ℝ => - scoreAntideriv a (-b) (-h)) = scoreAntideriv a b := by
    ext h
    rw [scoreAntideriv_neg]
    simp
  rw [hfn] at h1
  convert h1 using 2
  ring

theorem integrable_scoreDensity : Integrable scoreDensity := by
  have hIoi : IntegrableOn scoreDensity (Ioi (0 : ℝ)) :=
    integrableOn_Ioi_deriv_of_nonneg'
      (g := scoreAntideriv 1 0)
      (g' := scoreDensity)
      (a := 0) (l := (1 : ℝ) / 2)
      (fun x _ => by simpa using hasDerivAt_scoreAntideriv 1 0 x)
      (fun x _ => scoreDensity_nonneg x)
      (tendsto_scoreAntideriv_atTop 1 0)
  have hIio : IntegrableOn scoreDensity (Iio (0 : ℝ)) := by
    have hpre : ((fun x : ℝ => -x) ⁻¹' Ioi (0 : ℝ)) = Iio (0 : ℝ) := by
      ext x; simp
    have hemb := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding (f := scoreDensity) (s := Ioi 0)
    have hcomp_eq : (scoreDensity ∘ Neg.neg) = scoreDensity := by
      ext x; exact scoreDensity_neg x
    rw [hpre, hcomp_eq] at hemb
    exact hemb.mpr hIoi
  have hIic : IntegrableOn scoreDensity (Iic (0 : ℝ)) :=
    hIio.congr_set_ae Iio_ae_eq_Iic.symm
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact hIic.union hIoi

theorem integral_scoreDensity : ∫ h : ℝ, scoreDensity h = 1 := by
  have h := integral_of_hasDerivAt_of_tendsto
    (f := scoreAntideriv 1 0)
    (f' := scoreDensity)
    (fun x => by simpa using hasDerivAt_scoreAntideriv 1 0 x)
    integrable_scoreDensity
    (tendsto_scoreAntideriv_atBot 1 0)
    (tendsto_scoreAntideriv_atTop 1 0)
  linarith

theorem integrable_abs_mul_scoreDensity :
    Integrable (fun h : ℝ => |h| * scoreDensity h) := by
  have hIoi_id : IntegrableOn (fun h : ℝ => h * scoreDensity h) (Ioi (0 : ℝ)) :=
    integrableOn_Ioi_deriv_of_nonneg'
      (g := scoreAntideriv 0 1)
      (g' := fun h => h * scoreDensity h)
      (a := 0) (l := (0 : ℝ) / 2)
      (fun x _ => by simpa using hasDerivAt_scoreAntideriv 0 1 x)
      (fun x hx => mul_nonneg (mem_Ioi.mp hx).le (scoreDensity_nonneg x))
      (tendsto_scoreAntideriv_atTop 0 1)
  have hIoi : IntegrableOn (fun h : ℝ => |h| * scoreDensity h) (Ioi (0 : ℝ)) :=
    IntegrableOn.congr_fun hIoi_id
      (fun x hx => by rw [abs_of_pos (mem_Ioi.mp hx)]) measurableSet_Ioi
  have hIio : IntegrableOn (fun h : ℝ => |h| * scoreDensity h) (Iio (0 : ℝ)) := by
    have hpre : ((fun x : ℝ => -x) ⁻¹' Ioi (0 : ℝ)) = Iio (0 : ℝ) := by
      ext x; simp
    have hemb := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding (f := fun h : ℝ => |h| * scoreDensity h) (s := Ioi 0)
    have hcomp_eq : ((fun h : ℝ => |h| * scoreDensity h) ∘ Neg.neg) =
        fun h : ℝ => |h| * scoreDensity h := by
      ext x; simp [abs_neg, scoreDensity_neg]
    rw [hpre, hcomp_eq] at hemb
    exact hemb.mpr hIoi
  have hIic : IntegrableOn (fun h : ℝ => |h| * scoreDensity h) (Iic (0 : ℝ)) :=
    hIio.congr_set_ae Iio_ae_eq_Iic.symm
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact hIic.union hIoi

theorem integrable_mul_scoreDensity :
    Integrable (fun h : ℝ => h * scoreDensity h) := by
  refine integrable_abs_mul_scoreDensity.mono' ?_ ?_
  · exact (continuous_id.mul continuous_scoreDensity).aestronglyMeasurable
  · filter_upwards with h
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (scoreDensity_pos h)]

theorem integral_mul_scoreDensity : ∫ h : ℝ, h * scoreDensity h = 0 := by
  have h := integral_of_hasDerivAt_of_tendsto
    (f := scoreAntideriv 0 1)
    (f' := fun h => h * scoreDensity h)
    (fun x => by simpa using hasDerivAt_scoreAntideriv 0 1 x)
    integrable_mul_scoreDensity
    (tendsto_scoreAntideriv_atBot 0 1)
    (tendsto_scoreAntideriv_atTop 0 1)
  linarith

theorem integrable_posPart_scoreDensity (a b : ℝ) :
    Integrable (fun h : ℝ => max (a + b * h) 0 * scoreDensity h) := by
  have hdom : Integrable (fun h : ℝ => |a| * scoreDensity h + |b| * (|h| * scoreDensity h)) :=
    (integrable_scoreDensity.const_mul |a|).add (integrable_abs_mul_scoreDensity.const_mul |b|)
  refine hdom.mono' ?_ ?_
  · have hcont : Continuous (fun h : ℝ => max (a + b * h) 0 * scoreDensity h) :=
      ((continuous_const.add (continuous_const.mul continuous_id)).max continuous_const).mul
        continuous_scoreDensity
    exact hcont.aestronglyMeasurable
  · filter_upwards with h
    have hs : 0 ≤ scoreDensity h := scoreDensity_nonneg h
    have hmax_nn : 0 ≤ max (a + b * h) 0 := le_max_right _ _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hmax_nn hs)]
    have hmax_le : max (a + b * h) 0 ≤ |a| + |b| * |h| := by
      refine max_le ?_ (by positivity)
      calc a + b * h ≤ |a + b * h| := le_abs_self _
        _ ≤ |a| + |b * h| := abs_add_le _ _
        _ = |a| + |b| * |h| := by rw [abs_mul]
    calc max (a + b * h) 0 * scoreDensity h
        ≤ (|a| + |b| * |h|) * scoreDensity h := mul_le_mul_of_nonneg_right hmax_le hs
      _ = |a| * scoreDensity h + |b| * (|h| * scoreDensity h) := by ring

/-- Exact positive-part expectation of the score density:
`∫_{ℝ} max(a + b h, 0) / (2 (1 + h²)^{3/2}) dh = (a + √(a² + b²)) / 2` for all `a, b ∈ ℝ`. -/
theorem integral_posPart_scoreDensity (a b : ℝ) :
    ∫ h : ℝ, max (a + b * h) 0 * scoreDensity h = (a + Real.sqrt (a ^ 2 + b ^ 2)) / 2 := by
  have aux_pos : ∀ c : ℝ, 0 < c →
      ∫ h : ℝ, max (a + c * h) 0 * scoreDensity h = (a + Real.sqrt (a ^ 2 + c ^ 2)) / 2 := by
    intro c hc
    have hcompl : ∫ h : ℝ, max (a + c * h) 0 * scoreDensity h =
        ∫ h in Ioi (-a / c), max (a + c * h) 0 * scoreDensity h := by
      symm
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun h hh => ?_
      rw [mem_Ioi, not_lt] at hh
      have hle : a + c * h ≤ 0 := by
        have h1 : c * h ≤ c * (-a / c) := mul_le_mul_of_nonneg_left hh hc.le
        rw [mul_div_cancel₀ _ hc.ne'] at h1
        linarith
      rw [max_eq_right hle, zero_mul]
    have hcongr : ∫ h in Ioi (-a / c), max (a + c * h) 0 * scoreDensity h =
        ∫ h in Ioi (-a / c), (a + c * h) * scoreDensity h := by
      refine setIntegral_congr_fun measurableSet_Ioi fun h hh => ?_
      rw [mem_Ioi] at hh
      have hgt : 0 ≤ a + c * h := by
        have h1 : c * (-a / c) < c * h := mul_lt_mul_of_pos_left hh hc
        rw [mul_div_cancel₀ _ hc.ne'] at h1
        linarith
      rw [max_eq_left hgt]
    have hftc : ∫ h in Ioi (-a / c), (a + c * h) * scoreDensity h =
        a / 2 - scoreAntideriv a c (-a / c) :=
      integral_Ioi_of_hasDerivAt_of_nonneg'
        (fun x _ => hasDerivAt_scoreAntideriv a c x)
        (fun x hx => by
          rw [mem_Ioi] at hx
          have h1 : c * (-a / c) < c * x := mul_lt_mul_of_pos_left hx hc
          rw [mul_div_cancel₀ _ hc.ne'] at h1
          exact mul_nonneg (by linarith) (scoreDensity_nonneg x))
        (tendsto_scoreAntideriv_atTop a c)
    rw [hcompl, hcongr, hftc]
    unfold scoreAntideriv
    have hrad : Real.sqrt (1 + (-a / c) ^ 2) = Real.sqrt (a ^ 2 + c ^ 2) / c := by
      have hrew : 1 + (-a / c) ^ 2 = (a ^ 2 + c ^ 2) / c ^ 2 := by
        field_simp [hc.ne']
        ring
      rw [hrew, Real.sqrt_div (by positivity : 0 ≤ a ^ 2 + c ^ 2), Real.sqrt_sq hc.le]
    rw [hrad]
    have hrad_pos : 0 < Real.sqrt (a ^ 2 + c ^ 2) :=
      Real.sqrt_pos.mpr (by positivity)
    have hsq_ac : Real.sqrt (a ^ 2 + c ^ 2) * Real.sqrt (a ^ 2 + c ^ 2) = a ^ 2 + c ^ 2 :=
      Real.mul_self_sqrt (by positivity)
    field_simp [hc.ne', hrad_pos.ne']
    nlinarith [hsq_ac]
  rcases lt_trichotomy 0 b with hb_pos | rfl | hb_neg
  · exact aux_pos b hb_pos
  · simp only [zero_mul, add_zero, zero_pow two_ne_zero, Real.sqrt_sq_eq_abs]
    rw [integral_const_mul, integral_scoreDensity, mul_one]
    rcases le_total 0 a with ha | ha
    · rw [max_eq_left ha, abs_of_nonneg ha]; ring
    · rw [max_eq_right ha, abs_of_nonpos ha]; ring
  · have hneg_pos : 0 < -b := neg_pos.mpr hb_neg
    have hcomp := integral_neg_eq_self
      (fun h : ℝ => max (a + (-b) * h) 0 * scoreDensity h) volume
    have hrew : (fun h : ℝ => max (a + (-b) * (-h)) 0 * scoreDensity (-h)) =
        fun h : ℝ => max (a + b * h) 0 * scoreDensity h := by
      ext h
      rw [scoreDensity_neg]
      ring_nf
    rw [hrew] at hcomp
    rw [hcomp, aux_pos (-b) hneg_pos]
    congr 2
    ring_nf

/-! ## 2. Euclidean Gaussian kernel and `q`-dimensional score marginalization -/

/-- Conditional `q`-dimensional Gaussian kernel `(4 π α t)^{-q/2} exp(-‖z‖² / (4 α t))`. -/
def gaussKernel (q : ℕ) (α t : ℝ) (z : Euc q) : ℝ :=
  (4 * Real.pi * α * t) ^ (-(q : ℝ) / 2) * Real.exp (- ‖z‖ ^ 2 / (4 * α * t))

/-- Normalized Gaussian score `H_e(t, z) = ⟪e, z⟫ / (2 l √s t)` on `(0, ∞) × ℝ^q`. -/
def scoreVar {q : ℕ} (s l : ℝ) (e : Euc q) (p : ℝ × Euc q) : ℝ :=
  ⟪e, p.2⟫ / (2 * l * Real.sqrt s * p.1)

theorem gaussKernel_pos {q : ℕ} {α t : ℝ} (hα : 0 < α) (ht : 0 < t) (z : Euc q) :
    0 < gaussKernel q α t z := by
  unfold gaussKernel
  have hbase : 0 < 4 * Real.pi * α * t := by positivity
  positivity

theorem gaussKernel_nonneg {q : ℕ} {α t : ℝ} (hα : 0 < α) (ht : 0 < t) (z : Euc q) :
    0 ≤ gaussKernel q α t z :=
  (gaussKernel_pos hα ht z).le

theorem gaussKernel_neg {q : ℕ} (α t : ℝ) (z : Euc q) :
    gaussKernel q α t (-z) = gaussKernel q α t z := by
  simp [gaussKernel]

theorem integrable_gaussKernel {q : ℕ} {α t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    Integrable (gaussKernel q α t) := by
  let c : ℝ := (4 * Real.pi * α * t) ^ (-(1 : ℝ) / 2)
  let b : ℝ := (4 * α * t)⁻¹
  have hb : 0 < b := by positivity
  let f1 : ℝ → ℝ := fun x => c * Real.exp (-b * x ^ 2)
  have hf1 : Integrable f1 := (integrable_exp_neg_mul_sq hb).const_mul c
  have hprod : Integrable (fun w : Fin q → ℝ => ∏ i : Fin q, f1 (w i)) :=
    Integrable.fin_nat_prod fun _ => hf1
  have hmp := PiLp.volume_preserving_toLp (Fin q)
  have hemb := (MeasurableEquiv.toLp 2 (Fin q → ℝ)).measurableEmbedding
  have hcomp : Integrable (gaussKernel q α t ∘ @WithLp.toLp 2 (Fin q → ℝ)) := by
    refine hprod.congr (ae_of_all _ fun w => ?_)
    simp only [Function.comp_apply, gaussKernel, f1]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, ← Real.exp_sum]
    have hbase_pos : 0 < 4 * Real.pi * α * t := by positivity
    have hpow : c ^ q = (4 * Real.pi * α * t) ^ (-(q : ℝ) / 2) := by
      simp only [c]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_pos.le]
      congr 1
      ring
    have hnorm : ‖(@WithLp.toLp 2 (Fin q → ℝ)) w‖ ^ 2 = ∑ i : Fin q, (w i) ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)]
      simp [Real.norm_eq_abs, sq_abs]
    rw [hpow, hnorm]
    congr 2
    simp only [b]
    rw [← Finset.mul_sum]
    ring
  exact (hmp.integrable_comp_emb hemb).mp hcomp

theorem integral_gaussKernel {q : ℕ} {α t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    ∫ z : Euc q, gaussKernel q α t z = 1 := by
  have hb : 0 < (4 * α * t)⁻¹ := by positivity
  have hrew : (fun z : Euc q => gaussKernel q α t z) =
      fun z : Euc q => (4 * Real.pi * α * t) ^ (-(q : ℝ) / 2) *
        Real.exp (-(4 * α * t)⁻¹ * ‖z‖ ^ 2) := by
    ext z
    unfold gaussKernel
    ring_nf
  rw [hrew, integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm hb,
    finrank_euclideanSpace_fin]
  have hbase_pos : 0 < 4 * Real.pi * α * t := by positivity
  have hdiv : Real.pi / (4 * α * t)⁻¹ = 4 * Real.pi * α * t := by
    field_simp [Real.pi_pos.ne', hα.ne', ht.ne']
  rw [hdiv, ← Real.rpow_add hbase_pos]
  have hzero : -(q : ℝ) / 2 + (q : ℝ) / 2 = 0 := by ring
  rw [hzero, Real.rpow_zero]

/-- An orthonormal basis of `ℝ^q` whose first vector is any given unit vector `e`. -/
theorem exists_orthonormalBasis_first {q : ℕ} {e : Euc q} (he : ‖e‖ = 1) :
    ∃ (hq : 0 < q) (b : OrthonormalBasis (Fin q) ℝ (Euc q)), b ⟨0, hq⟩ = e := by
  have hq : 0 < q := by
    by_contra! hq0
    have hq_eq : q = 0 := Nat.le_zero.mp hq0
    subst hq_eq
    have he0 : e = 0 := Subsingleton.elim e 0
    rw [he0, norm_zero] at he
    norm_num at he
  let i₀ : Fin q := ⟨0, hq⟩
  have horth : Orthonormal ℝ (({i₀} : Set (Fin q)).domRestrict (fun _ : Fin q => e)) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    rw [mem_singleton_iff] at hi hj
    subst hi; subst hj
    simp [he]
  have hcard : Module.finrank ℝ (Euc q) = Fintype.card (Fin q) := by
    rw [finrank_euclideanSpace_fin, Fintype.card_fin]
  obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq hcard
  exact ⟨hq, b, hb i₀ (mem_singleton i₀)⟩

/-- Marginalization of any score function `ψ (⟪e, z⟫ / (2 l √s t))` against `gaussKernel q (s l²) t`
along a unit vector `e ∈ ℝ^q`: reduces the `q`-dimensional integral to the 1D `condScoreDensity t`. -/
theorem integral_score_comp_gaussKernel {q : ℕ} {s l t : ℝ}
    (hs : 0 < s) (hl : 0 < l) (ht : 0 < t)
    {e : Euc q} (he : ‖e‖ = 1) (ψ : ℝ → ℝ) :
    (Integrable (fun h : ℝ => ψ h * condScoreDensity t h) →
      Integrable (fun z : Euc q =>
        ψ (⟪e, z⟫ / (2 * l * Real.sqrt s * t)) * gaussKernel q (s * l ^ 2) t z)) ∧
    ∫ z : Euc q, ψ (⟪e, z⟫ / (2 * l * Real.sqrt s * t)) * gaussKernel q (s * l ^ 2) t z =
      ∫ h : ℝ, ψ h * condScoreDensity t h := by
  obtain ⟨hq, b, hb0⟩ := exists_orthonormalBasis_first he
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  set α : ℝ := s * l ^ 2
  have hα : 0 < α := by positivity
  set σ : ℝ := 2 * l * Real.sqrt s * t
  have hσ : 0 < σ := by positivity
  let c : ℝ := (4 * Real.pi * α * t) ^ (-(1 : ℝ) / 2)
  let g1 : ℝ → ℝ := fun x => c * Real.exp (-(4 * α * t)⁻¹ * x ^ 2)
  have hg1_int : Integrable g1 :=
    (integrable_exp_neg_mul_sq (by positivity : 0 < (4 * α * t)⁻¹)).const_mul c
  have hg1_val : ∫ x : ℝ, g1 x = 1 := by
    simp only [g1, c]
    rw [integral_const_mul, integral_gaussian, Real.sqrt_eq_rpow]
    have hdiv : Real.pi / (4 * α * t)⁻¹ = 4 * Real.pi * α * t := by
      field_simp [Real.pi_pos.ne', hα.ne', ht.ne']
    have hbase_pos : 0 < 4 * Real.pi * α * t := by positivity
    rw [hdiv, ← Real.rpow_add hbase_pos]
    norm_num
  let f : Fin (n + 1) → ℝ → ℝ :=
    Fin.cases (fun x => ψ (x / σ) * g1 x) (fun _ => g1)
  have hf0_rel : ∀ x : ℝ, g1 (σ * x) * σ = condScoreDensity t x := by
    intro x
    simp only [g1, c, condScoreDensity]
    have hσ_sq : σ ^ 2 = 4 * α * t ^ 2 := by
      simp only [σ, α]
      have hs_sq : (Real.sqrt s) ^ 2 = s := Real.sq_sqrt hs.le
      calc (2 * l * Real.sqrt s * t) ^ 2 = 4 * (Real.sqrt s) ^ 2 * l ^ 2 * t ^ 2 := by ring
        _ = 4 * (s * l ^ 2) * t ^ 2 := by rw [hs_sq]; ring
    have hexp_arg : -(4 * α * t)⁻¹ * (σ * x) ^ 2 = -t * x ^ 2 := by
      calc -(4 * α * t)⁻¹ * (σ * x) ^ 2 = -(4 * α * t)⁻¹ * (σ ^ 2 * x ^ 2) := by ring
        _ = -(4 * α * t)⁻¹ * ((4 * α * t ^ 2) * x ^ 2) := by rw [hσ_sq]
        _ = -t * x ^ 2 := by field_simp [hα.ne', ht.ne']
    have hpref : (4 * Real.pi * α * t) ^ (-(1 : ℝ) / 2) * σ = Real.sqrt (t / Real.pi) := by
      have hbase_pos : 0 < 4 * Real.pi * α * t := by positivity
      rw [show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring, Real.rpow_neg hbase_pos.le,
        ← Real.sqrt_eq_rpow]
      have hquot : σ / Real.sqrt (4 * Real.pi * α * t) = Real.sqrt (t / Real.pi) := by
        rw [← Real.sqrt_sq hσ.le, ← Real.sqrt_div (sq_nonneg σ), hσ_sq]
        congr 1
        field_simp [Real.pi_pos.ne', hα.ne', ht.ne']
      calc (Real.sqrt (4 * Real.pi * α * t))⁻¹ * σ = σ / Real.sqrt (4 * Real.pi * α * t) := by
            ring
        _ = Real.sqrt (t / Real.pi) := hquot
    rw [hexp_arg]
    calc (4 * Real.pi * α * t) ^ (-(1 : ℝ) / 2) * Real.exp (-t * x ^ 2) * σ
        = ((4 * Real.pi * α * t) ^ (-(1 : ℝ) / 2) * σ) * Real.exp (-t * x ^ 2) := by ring
      _ = Real.sqrt (t / Real.pi) * Real.exp (-t * x ^ 2) := by rw [hpref]
  have hf0_eq : ∫ x : ℝ, f 0 x = ∫ h : ℝ, ψ h * condScoreDensity t h := by
    simp only [f, Fin.cases_zero]
    have hsub := Measure.integral_comp_mul_left (fun x : ℝ => ψ (x / σ) * g1 x) (a := σ)
    have hcalc : ∫ h : ℝ, ψ h * condScoreDensity t h = ∫ x : ℝ, ψ (x / σ) * g1 x := by
      calc ∫ h : ℝ, ψ h * condScoreDensity t h
          = ∫ h : ℝ, σ * (ψ ((σ * h) / σ) * g1 (σ * h)) := by
            refine integral_congr_ae (ae_of_all _ fun h => ?_)
            dsimp only
            rw [mul_div_cancel_left₀ h hσ.ne', ← hf0_rel h]
            ring
        _ = σ * ∫ h : ℝ, ψ ((σ * h) / σ) * g1 (σ * h) := integral_const_mul _ _
        _ = σ * (|σ⁻¹| • ∫ x : ℝ, ψ (x / σ) * g1 x) := by rw [hsub]
        _ = ∫ x : ℝ, ψ (x / σ) * g1 x := by
            rw [smul_eq_mul, abs_of_pos (inv_pos.mpr hσ), ← mul_assoc, mul_inv_cancel₀ hσ.ne',
              one_mul]
    exact hcalc.symm
  let Φ : (Fin (n + 1) → ℝ) → Euc (n + 1) := fun w => b.repr.symm (WithLp.toLp 2 w)
  have hmp_Φ : MeasurePreserving Φ volume volume :=
    b.measurePreserving_repr_symm.comp (PiLp.volume_preserving_toLp (Fin (n + 1)))
  have hemb_Φ : MeasurableEmbedding Φ :=
    b.measurableEquiv.symm.measurableEmbedding.comp
      (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).measurableEmbedding
  have hΦ_eval : ∀ w : Fin (n + 1) → ℝ,
      ψ (⟪e, Φ w⟫ / σ) * gaussKernel (n + 1) α t (Φ w) = ∏ i : Fin (n + 1), f i (w i) := by
    intro w
    have he_eq : e = b.repr.symm (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)) := by
      rw [← hb0]
      change b 0 = b.repr.symm (EuclideanSpace.single 0 1)
      rw [← OrthonormalBasis.repr_symm_single]
    have hinner : ⟪e, Φ w⟫ = w 0 := by
      simp only [Φ, he_eq, LinearIsometryEquiv.inner_map_map]
      simp [PiLp.inner_apply]
    have hnorm : ‖Φ w‖ ^ 2 = ∑ i : Fin (n + 1), (w i) ^ 2 := by
      simp only [Φ, LinearIsometryEquiv.norm_map]
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)]
      simp [Real.norm_eq_abs, sq_abs]
    rw [hinner, Fin.prod_univ_succ]
    simp only [f, Fin.cases_zero, Fin.cases_succ, gaussKernel, hnorm]
    simp only [g1]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, ← Real.exp_sum]
    have hbase_pos : 0 < 4 * Real.pi * α * t := by positivity
    have hc_pow : c * c ^ n = (4 * Real.pi * α * t) ^ (-((n + 1 : ℕ) : ℝ) / 2) := by
      have h1 : c * c ^ n = c ^ (n + 1) := (pow_succ' c n).symm
      rw [h1]
      simp only [c]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_pos.le]
      congr 1
      ring
    have hexp_sum : Real.exp (-(4 * α * t)⁻¹ * (w 0) ^ 2) *
        Real.exp (∑ j : Fin n, -(4 * α * t)⁻¹ * (w j.succ) ^ 2) =
        Real.exp (- (∑ i : Fin (n + 1), (w i) ^ 2) / (4 * α * t)) := by
      rw [← Real.exp_add]
      congr 1
      rw [Fin.sum_univ_succ, ← Finset.mul_sum]
      ring
    rw [← hc_pow, ← hexp_sum]
    ring
  refine ⟨fun hψ_int => ?_, ?_⟩
  · have hf0_int : Integrable (f 0) := by
      simp only [f, Fin.cases_zero]
      have hcomp_int : Integrable (fun h : ℝ => σ * (ψ h * g1 (σ * h))) := by
        refine hψ_int.congr (ae_of_all _ fun h => ?_)
        dsimp only
        rw [← hf0_rel h]
        ring
      have h1 : Integrable (fun h : ℝ => ψ h * g1 (σ * h)) := by
        refine (hcomp_int.const_mul σ⁻¹).congr (ae_of_all _ fun h => ?_)
        dsimp only
        rw [← mul_assoc, inv_mul_cancel₀ hσ.ne', one_mul]
      have h2 : Integrable (fun h : ℝ => (fun x : ℝ => ψ (x / σ) * g1 x) (σ * h)) := by
        refine h1.congr (ae_of_all _ fun h => ?_)
        dsimp only
        rw [mul_div_cancel_left₀ h hσ.ne']
      exact (integrable_comp_mul_left_iff (fun x : ℝ => ψ (x / σ) * g1 x) hσ.ne').mp h2
    have hall : ∀ i : Fin (n + 1), Integrable (f i) :=
      Fin.cases hf0_int (fun _ => hg1_int)
    have hprod_int : Integrable (fun w : Fin (n + 1) → ℝ => ∏ i : Fin (n + 1), f i (w i)) :=
      Integrable.fin_nat_prod hall
    have hcomp_Φ : Integrable ((fun z : Euc (n + 1) =>
        ψ (⟪e, z⟫ / σ) * gaussKernel (n + 1) α t z) ∘ Φ) :=
      hprod_int.congr (ae_of_all _ fun w => (hΦ_eval w).symm)
    exact (hmp_Φ.integrable_comp_emb hemb_Φ).mp hcomp_Φ
  · rw [← hmp_Φ.integral_comp hemb_Φ]
    simp_rw [hΦ_eval]
    rw [integral_fin_nat_prod_volume_eq_prod, Fin.prod_univ_succ]
    simp only [f, Fin.cases_succ] at *
    simp_rw [hg1_val, Finset.prod_const_one, mul_one]
    exact hf0_eq

/-! ## 3. Joint `(T, Z)` mixture measure and `q`-dimensional score identities -/

/-- Joint probability density `exp(-t) * gaussKernel q (s l²) t z` on `(0, ∞) × ℝ^q`. -/
def mixDensity (q : ℕ) (s l : ℝ) (p : ℝ × Euc q) : ℝ :=
  Real.exp (-p.1) * gaussKernel q (s * l ^ 2) p.1 p.2

/-- Base product measure `(volume.restrict (0, ∞)) × volume` on `ℝ × ℝ^q`. -/
def mixBaseMeasure (q : ℕ) : Measure (ℝ × Euc q) :=
  (volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure (Euc q))

theorem mixBaseMeasure_eq_restrict {q : ℕ} :
    mixBaseMeasure q =
      (volume : Measure (ℝ × Euc q)).restrict (Ioi (0 : ℝ) ×ˢ (univ : Set (Euc q))) := by
  unfold mixBaseMeasure
  rw [Measure.volume_eq_prod, Measure.restrict_prod_eq_prod_univ]

theorem ae_mixDensity_nonneg {q : ℕ} {s l : ℝ} (hs : 0 < s) (hl : 0 < l) :
    ∀ᵐ p ∂(mixBaseMeasure q), 0 ≤ mixDensity q s l p := by
  rw [mixBaseMeasure_eq_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)] with p hp
  exact mul_nonneg (Real.exp_pos _).le (gaussKernel_nonneg (by positivity) hp.1 p.2)

theorem continuousOn_mixDensity {q : ℕ} {s l : ℝ} (hs : 0 < s) (hl : 0 < l) :
    ContinuousOn (mixDensity q s l) (Ioi (0 : ℝ) ×ˢ (univ : Set (Euc q))) := by
  intro p ⟨hp, _⟩
  rw [mem_Ioi] at hp
  unfold mixDensity gaussKernel
  refine ContinuousAt.continuousWithinAt ?_
  have hbase_ne : 4 * Real.pi * (s * l ^ 2) * p.1 ≠ 0 := by positivity
  refine (Real.continuous_exp.continuousAt.comp continuousAt_fst.neg).mul ?_
  refine (ContinuousAt.rpow_const (continuousAt_const.mul continuousAt_fst)
    (Or.inl hbase_ne)).mul ?_
  refine Real.continuous_exp.continuousAt.comp ?_
  exact (continuous_norm.continuousAt.comp continuousAt_snd |>.pow 2 |>.neg).div
    (continuousAt_const.mul continuousAt_fst) (by positivity)

theorem integrable_mixDensity {q : ℕ} {s l : ℝ} (hs : 0 < s) (hl : 0 < l) :
    Integrable (mixDensity q s l) (mixBaseMeasure q) := by
  have hα : 0 < s * l ^ 2 := by positivity
  have haesm : AEStronglyMeasurable (mixDensity q s l) (mixBaseMeasure q) := by
    rw [mixBaseMeasure_eq_restrict]
    exact (continuousOn_mixDensity hs hl).aestronglyMeasurable
      (measurableSet_Ioi.prod MeasurableSet.univ)
  refine ⟨haesm, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  have hmeas_ofReal : AEMeasurable (fun p => ENNReal.ofReal ‖mixDensity q s l p‖)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure (Euc q))) :=
    ENNReal.measurable_ofReal.comp_aemeasurable haesm.norm.aemeasurable
  unfold mixBaseMeasure
  rw [lintegral_prod _ hmeas_ofReal]
  have h_inner : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      ∫⁻ z : Euc q, ENNReal.ofReal ‖mixDensity q s l (t, z)‖ =
        ENNReal.ofReal (Real.exp (-t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [mem_Ioi] at ht
    have h_eq : (fun z : Euc q => ENNReal.ofReal ‖mixDensity q s l (t, z)‖) =
        fun z : Euc q => ENNReal.ofReal (Real.exp (-t) * gaussKernel q (s * l ^ 2) t z) := by
      ext z
      unfold mixDensity
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (gaussKernel_nonneg hα ht z))]
    rw [h_eq, ← ofReal_integral_eq_lintegral_ofReal
      ((integrable_gaussKernel hα ht).const_mul (Real.exp (-t)))
      (ae_of_all _ fun z => mul_nonneg (Real.exp_pos _).le (gaussKernel_nonneg hα ht z)),
      integral_const_mul, integral_gaussKernel hα ht, mul_one]
  rw [lintegral_congr_ae h_inner]
  have hexp_int : IntegrableOn (fun t : ℝ => Real.exp (-t)) (Ioi (0 : ℝ)) := by
    simpa using integrableOn_rpow_mul_exp_neg_rpow (by norm_num : (-1 : ℝ) < 0) zero_lt_one
  rw [← ofReal_integral_eq_lintegral_ofReal hexp_int
    (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  exact ENNReal.ofReal_lt_top

theorem integral_mixDensity {q : ℕ} {s l : ℝ} (hs : 0 < s) (hl : 0 < l) :
    ∫ p, mixDensity q s l p ∂(mixBaseMeasure q) = 1 := by
  have hα : 0 < s * l ^ 2 := by positivity
  unfold mixBaseMeasure
  rw [integral_prod _ (integrable_mixDensity hs hl)]
  have hcongr : ∫ t in Ioi (0 : ℝ), (∫ z : Euc q, mixDensity q s l (t, z)) =
      ∫ t in Ioi (0 : ℝ), Real.exp (-t ^ (1 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [mem_Ioi] at ht
    unfold mixDensity
    dsimp only
    rw [integral_const_mul, integral_gaussKernel hα ht, mul_one, Real.rpow_one]
  rw [hcongr, integral_exp_neg_rpow zero_lt_one]
  norm_num [Real.Gamma_two]

/-- Uniform `L¹` Gaussian gradient bound:
`∫_{ℝ^q} (‖z‖ / (2 α t)) * gaussKernel q α t z dz ≤ 2^{q/2} / √(α t)` for all `α, t > 0`. -/
theorem integrable_norm_div_mul_gaussKernel {q : ℕ} {α t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    Integrable (fun z : Euc q => (‖z‖ / (2 * α * t)) * gaussKernel q α t z) ∧
    ∫ z : Euc q, (‖z‖ / (2 * α * t)) * gaussKernel q α t z ≤
      (2 : ℝ) ^ ((q : ℝ) / 2) * (Real.sqrt (α * t))⁻¹ := by
  -- Use `x ≤ x² / 2 + 1 ≤ exp (x² / 2)` at `x = ‖z‖ / √(4 α t)`!
  let dom : Euc q → ℝ := fun z =>
    (Real.sqrt (α * t))⁻¹ * (2 : ℝ) ^ ((q : ℝ) / 2) * gaussKernel q (2 * α) t z
  have hdom_int : Integrable dom :=
    (integrable_gaussKernel (by positivity : 0 < 2 * α) ht).const_mul _
  have hpt : ∀ z : Euc q,
      (‖z‖ / (2 * α * t)) * gaussKernel q α t z ≤ dom z := by
    intro z
    set r : ℝ := ‖z‖ / Real.sqrt (4 * α * t)
    have hr_le : r ≤ Real.exp (r ^ 2 / 2) := by
      have hsq : 0 ≤ (r - 1) ^ 2 := sq_nonneg _
      have h1 : r ≤ r ^ 2 / 2 + 1 := by nlinarith
      exact h1.trans (Real.add_one_le_exp (r ^ 2 / 2))
    have hr_sq : r ^ 2 / 2 = ‖z‖ ^ 2 / (8 * α * t) := by
      simp only [r]
      rw [div_pow, Real.sq_sqrt (by positivity : 0 ≤ 4 * α * t)]
      ring
    rw [hr_sq] at hr_le
    have hcoeff : ‖z‖ / (2 * α * t) = (Real.sqrt (α * t))⁻¹ * r := by
      simp only [r]
      have hsqrt4 : Real.sqrt (4 * α * t) = 2 * Real.sqrt (α * t) := by
        rw [show 4 * α * t = 4 * (α * t) by ring, Real.sqrt_mul (by norm_num),
          show Real.sqrt 4 = (2 : ℝ) by norm_num]
      rw [hsqrt4]
      have hsq_at : (Real.sqrt (α * t)) ^ 2 = α * t :=
        Real.sq_sqrt (by positivity)
      have hne : Real.sqrt (α * t) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hne, hα.ne', ht.ne']
      rw [hsq_at]
      ring
    have hpow2 : (4 * Real.pi * α * t) ^ (-(q : ℝ) / 2) =
        (2 : ℝ) ^ ((q : ℝ) / 2) * (4 * Real.pi * (2 * α) * t) ^ (-(q : ℝ) / 2) := by
      have hb1 : 0 < 4 * Real.pi * α * t := by positivity
      rw [show 4 * Real.pi * (2 * α) * t = 2 * (4 * Real.pi * α * t) by ring,
        Real.mul_rpow two_pos.le hb1.le, ← mul_assoc,
        ← Real.rpow_add two_pos]
      have hz : ((q : ℝ) / 2) + (-(q : ℝ) / 2) = 0 := by ring
      rw [hz, Real.rpow_zero, one_mul]
    have hexp_split : Real.exp (- ‖z‖ ^ 2 / (4 * α * t)) =
        Real.exp (- (‖z‖ ^ 2 / (8 * α * t))) * Real.exp (- ‖z‖ ^ 2 / (4 * (2 * α) * t)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hr_prod : r * Real.exp (- (‖z‖ ^ 2 / (8 * α * t))) ≤ 1 := by
      calc r * Real.exp (- (‖z‖ ^ 2 / (8 * α * t)))
          ≤ Real.exp (‖z‖ ^ 2 / (8 * α * t)) * Real.exp (- (‖z‖ ^ 2 / (8 * α * t))) :=
            mul_le_mul_of_nonneg_right hr_le (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    unfold gaussKernel dom
    rw [hcoeff, hpow2, hexp_split]
    calc ((Real.sqrt (α * t))⁻¹ * r) *
          ((2 : ℝ) ^ ((q : ℝ) / 2) * (4 * Real.pi * (2 * α) * t) ^ (-(q : ℝ) / 2) *
            (Real.exp (- (‖z‖ ^ 2 / (8 * α * t))) * Real.exp (- ‖z‖ ^ 2 / (4 * (2 * α) * t))))
        = (Real.sqrt (α * t))⁻¹ * (2 : ℝ) ^ ((q : ℝ) / 2) *
            (r * Real.exp (- (‖z‖ ^ 2 / (8 * α * t)))) *
            ((4 * Real.pi * (2 * α) * t) ^ (-(q : ℝ) / 2) *
              Real.exp (- ‖z‖ ^ 2 / (4 * (2 * α) * t))) := by ring
      _ ≤ (Real.sqrt (α * t))⁻¹ * (2 : ℝ) ^ ((q : ℝ) / 2) * 1 *
            ((4 * Real.pi * (2 * α) * t) ^ (-(q : ℝ) / 2) *
              Real.exp (- ‖z‖ ^ 2 / (4 * (2 * α) * t))) := by
          gcongr
      _ = (Real.sqrt (α * t))⁻¹ * (2 : ℝ) ^ ((q : ℝ) / 2) *
            ((4 * Real.pi * (2 * α) * t) ^ (-(q : ℝ) / 2) *
              Real.exp (- ‖z‖ ^ 2 / (4 * (2 * α) * t))) := by ring
  have hint : Integrable (fun z : Euc q => (‖z‖ / (2 * α * t)) * gaussKernel q α t z) := by
    refine hdom_int.mono' ?_ ?_
    · have hcont : Continuous (fun z : Euc q => (‖z‖ / (2 * α * t)) * gaussKernel q α t z) := by
        unfold gaussKernel
        fun_prop
      exact hcont.aestronglyMeasurable
    · filter_upwards with z
      have hnn : 0 ≤ (‖z‖ / (2 * α * t)) * gaussKernel q α t z :=
        mul_nonneg (by positivity) (gaussKernel_nonneg hα ht z)
      rw [Real.norm_of_nonneg hnn]
      exact hpt z
  refine ⟨hint, ?_⟩
  calc ∫ z : Euc q, (‖z‖ / (2 * α * t)) * gaussKernel q α t z
      ≤ ∫ z : Euc q, dom z := integral_mono hint hdom_int hpt
    _ = (2 : ℝ) ^ ((q : ℝ) / 2) * (Real.sqrt (α * t))⁻¹ := by
        simp only [dom, integral_const_mul, integral_gaussKernel (by positivity : 0 < 2 * α) ht]
        ring

theorem integrable_scoreVar_mixDensity {q : ℕ} {s l : ℝ} (hs : 0 < s) (hl : 0 < l)
    (e : Euc q) :
    Integrable (fun p => scoreVar s l e p * mixDensity q s l p) (mixBaseMeasure q) := by
  have hα : 0 < s * l ^ 2 := by positivity
  have hcont : ContinuousOn (fun p => scoreVar s l e p * mixDensity q s l p)
      (Ioi (0 : ℝ) ×ˢ (univ : Set (Euc q))) := by
    intro p ⟨hp, _⟩
    rw [mem_Ioi] at hp
    refine ContinuousAt.continuousWithinAt ?_
    have hscore_cont : ContinuousAt (scoreVar s l e) p := by
      unfold scoreVar
      exact (ContinuousAt.inner continuousAt_const continuousAt_snd).div
        (continuousAt_const.mul continuousAt_fst) (by positivity)
    exact hscore_cont.mul ((continuousOn_mixDensity hs hl).continuousAt
      ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨hp, trivial⟩))
  have haesm : AEStronglyMeasurable (fun p => scoreVar s l e p * mixDensity q s l p)
      (mixBaseMeasure q) := by
    rw [mixBaseMeasure_eq_restrict]
    exact hcont.aestronglyMeasurable (measurableSet_Ioi.prod MeasurableSet.univ)
  refine ⟨haesm, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  have hmeas_ofReal :
      AEMeasurable (fun p => ENNReal.ofReal ‖scoreVar s l e p * mixDensity q s l p‖)
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure (Euc q))) :=
    ENNReal.measurable_ofReal.comp_aemeasurable haesm.norm.aemeasurable
  unfold mixBaseMeasure
  rw [lintegral_prod _ hmeas_ofReal]
  set C : ℝ := ‖e‖ * l * Real.sqrt s * (2 : ℝ) ^ ((q : ℝ) / 2) * (Real.sqrt (s * l ^ 2))⁻¹
  have h_inner_le : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      ∫⁻ z : Euc q, ENNReal.ofReal ‖scoreVar s l e (t, z) * mixDensity q s l (t, z)‖ ≤
        ENNReal.ofReal (C * (t ^ (-(1 : ℝ) / 2) * Real.exp (-t))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [mem_Ioi] at ht
    obtain ⟨hnorm_int, hnorm_le⟩ := integrable_norm_div_mul_gaussKernel hα ht
    have hdom_z : Integrable (fun z : Euc q =>
        Real.exp (-t) * ‖e‖ * l * Real.sqrt s *
          ((‖z‖ / (2 * (s * l ^ 2) * t)) * gaussKernel q (s * l ^ 2) t z)) :=
      hnorm_int.const_mul _
    have hpt_z : ∀ z : Euc q,
        ‖scoreVar s l e (t, z) * mixDensity q s l (t, z)‖ ≤
          Real.exp (-t) * ‖e‖ * l * Real.sqrt s *
            ((‖z‖ / (2 * (s * l ^ 2) * t)) * gaussKernel q (s * l ^ 2) t z) := by
      intro z
      unfold scoreVar mixDensity
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
        abs_of_pos (gaussKernel_pos hα ht z), abs_div,
        abs_of_pos (by positivity : 0 < 2 * l * Real.sqrt s * t)]
      have hcs_ez : |⟪e, z⟫| ≤ ‖e‖ * ‖z‖ := abs_real_inner_le_norm e z
      have hrel : ‖e‖ * ‖z‖ / (2 * l * Real.sqrt s * t) =
          ‖e‖ * l * Real.sqrt s * (‖z‖ / (2 * (s * l ^ 2) * t)) := by
        have hs_sq : (Real.sqrt s) ^ 2 = s := Real.sq_sqrt hs.le
        have h1 : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
        field_simp [hl.ne', h1.ne', hs.ne', ht.ne']
        rw [hs_sq]
      have hg_nn : 0 ≤ Real.exp (-t) * gaussKernel q (s * l ^ 2) t z :=
        mul_nonneg (Real.exp_pos _).le (gaussKernel_nonneg hα ht z)
      calc |⟪e, z⟫| / (2 * l * Real.sqrt s * t) * (Real.exp (-t) * gaussKernel q (s * l ^ 2) t z)
          ≤ (‖e‖ * ‖z‖ / (2 * l * Real.sqrt s * t)) *
              (Real.exp (-t) * gaussKernel q (s * l ^ 2) t z) := by
            exact mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right hcs_ez (by positivity)) hg_nn
        _ = Real.exp (-t) * ‖e‖ * l * Real.sqrt s *
              ((‖z‖ / (2 * (s * l ^ 2) * t)) * gaussKernel q (s * l ^ 2) t z) := by
            rw [hrel]
            ring
    calc ∫⁻ z : Euc q, ENNReal.ofReal ‖scoreVar s l e (t, z) * mixDensity q s l (t, z)‖
        ≤ ∫⁻ z : Euc q, ENNReal.ofReal
            (Real.exp (-t) * ‖e‖ * l * Real.sqrt s *
              ((‖z‖ / (2 * (s * l ^ 2) * t)) * gaussKernel q (s * l ^ 2) t z)) :=
          lintegral_mono fun z => ENNReal.ofReal_le_ofReal (hpt_z z)
      _ = ENNReal.ofReal (Real.exp (-t) * ‖e‖ * l * Real.sqrt s *
            ∫ z : Euc q, (‖z‖ / (2 * (s * l ^ 2) * t)) * gaussKernel q (s * l ^ 2) t z) := by
          rw [← ofReal_integral_eq_lintegral_ofReal hdom_z
            (ae_of_all _ fun z => mul_nonneg (by positivity)
              (mul_nonneg (by positivity) (gaussKernel_nonneg hα ht z))),
            integral_const_mul]
      _ ≤ ENNReal.ofReal (C * (t ^ (-(1 : ℝ) / 2) * Real.exp (-t))) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hrt : (Real.sqrt ((s * l ^ 2) * t))⁻¹ =
              (Real.sqrt (s * l ^ 2))⁻¹ * t ^ (-(1 : ℝ) / 2) := by
            rw [Real.sqrt_mul hα.le, mul_inv,
              show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring, Real.rpow_neg ht.le,
              ← Real.sqrt_eq_rpow]
          calc Real.exp (-t) * ‖e‖ * l * Real.sqrt s *
                (∫ z : Euc q, (‖z‖ / (2 * (s * l ^ 2) * t)) * gaussKernel q (s * l ^ 2) t z)
              ≤ Real.exp (-t) * ‖e‖ * l * Real.sqrt s *
                  ((2 : ℝ) ^ ((q : ℝ) / 2) * (Real.sqrt ((s * l ^ 2) * t))⁻¹) := by
                gcongr
            _ = C * (t ^ (-(1 : ℝ) / 2) * Real.exp (-t)) := by
                rw [hrt]
                simp only [C]
                ring
  refine (lintegral_mono_ae h_inner_le).trans_lt ?_
  have ht_int : IntegrableOn (fun t : ℝ => C * (t ^ (-(1 : ℝ) / 2) * Real.exp (-t))) (Ioi 0) := by
    have h0 : IntegrableOn (fun t : ℝ => t ^ (-(1 : ℝ) / 2) * Real.exp (-t ^ (1 : ℝ))) (Ioi 0) :=
      integrableOn_rpow_mul_exp_neg_rpow (by norm_num : (-1 : ℝ) < -(1 : ℝ) / 2) zero_lt_one
    refine IntegrableOn.congr_fun (Integrable.const_mul h0 C) (fun t ht => ?_) measurableSet_Ioi
    rw [Real.rpow_one]
  rw [← ofReal_integral_eq_lintegral_ofReal ht_int]
  · exact ENNReal.ofReal_lt_top
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [mem_Ioi] at ht
    have hC_nn : 0 ≤ C := by positivity
    positivity

theorem integral_scoreVar_mixDensity {q : ℕ} {s l : ℝ} (hs : 0 < s) (hl : 0 < l)
    (e : Euc q) :
    ∫ p, scoreVar s l e p * mixDensity q s l p ∂(mixBaseMeasure q) = 0 := by
  unfold mixBaseMeasure
  rw [integral_prod _ (integrable_scoreVar_mixDensity hs hl e)]
  have hzero_inner : ∀ t ∈ Ioi (0 : ℝ),
      (∫ z : Euc q, scoreVar s l e (t, z) * mixDensity q s l (t, z)) = 0 := by
    intro t _
    unfold scoreVar mixDensity
    dsimp only
    have hodd : ∀ z : Euc q,
        (⟪e, -z⟫ / (2 * l * Real.sqrt s * t)) *
          (Real.exp (-t) * gaussKernel q (s * l ^ 2) t (-z)) =
        - ((⟪e, z⟫ / (2 * l * Real.sqrt s * t)) *
          (Real.exp (-t) * gaussKernel q (s * l ^ 2) t z)) := by
      intro z
      rw [inner_neg_right, gaussKernel_neg]
      ring
    have hneg := integral_neg_eq_self
      (fun z : Euc q => (⟪e, z⟫ / (2 * l * Real.sqrt s * t)) *
        (Real.exp (-t) * gaussKernel q (s * l ^ 2) t z)) volume
    have hneg2 : ∫ z : Euc q,
        (⟪e, -z⟫ / (2 * l * Real.sqrt s * t)) *
          (Real.exp (-t) * gaussKernel q (s * l ^ 2) t (-z)) =
        - (∫ z : Euc q, (⟪e, z⟫ / (2 * l * Real.sqrt s * t)) *
          (Real.exp (-t) * gaussKernel q (s * l ^ 2) t z)) := by
      simp_rw [hodd]
      exact integral_neg _
    linarith
  rw [setIntegral_congr_fun measurableSet_Ioi hzero_inner, integral_zero]

theorem integrable_posPart_scoreVar_mixDensity {q : ℕ} {s l : ℝ}
    (hs : 0 < s) (hl : 0 < l) (e : Euc q) (a b : ℝ) :
    Integrable (fun p => max (a + b * scoreVar s l e p) 0 * mixDensity q s l p)
      (mixBaseMeasure q) := by
  have hdom : Integrable
      (fun p => |a| * mixDensity q s l p +
        |b| * ‖scoreVar s l e p * mixDensity q s l p‖) (mixBaseMeasure q) :=
    ((integrable_mixDensity hs hl).const_mul |a|).add
      ((integrable_scoreVar_mixDensity hs hl e).norm.const_mul |b|)
  have hcont : ContinuousOn
      (fun p => max (a + b * scoreVar s l e p) 0 * mixDensity q s l p)
      (Ioi (0 : ℝ) ×ˢ (univ : Set (Euc q))) := by
    intro p ⟨hp, _⟩
    rw [mem_Ioi] at hp
    refine ContinuousAt.continuousWithinAt ?_
    have hscore_cont : ContinuousAt (scoreVar s l e) p := by
      unfold scoreVar
      exact (ContinuousAt.inner continuousAt_const continuousAt_snd).div
        (continuousAt_const.mul continuousAt_fst) (by positivity)
    have hmax_cont : ContinuousAt (fun p => max (a + b * scoreVar s l e p) 0) p :=
      (continuousAt_const.add (continuousAt_const.mul hscore_cont)).max continuousAt_const
    exact hmax_cont.mul ((continuousOn_mixDensity hs hl).continuousAt
      ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨hp, trivial⟩))
  have haesm : AEStronglyMeasurable
      (fun p => max (a + b * scoreVar s l e p) 0 * mixDensity q s l p) (mixBaseMeasure q) := by
    rw [mixBaseMeasure_eq_restrict]
    exact hcont.aestronglyMeasurable (measurableSet_Ioi.prod MeasurableSet.univ)
  refine hdom.mono' haesm ?_
  filter_upwards [ae_mixDensity_nonneg hs hl] with p hρ0
  have hmax_nn : 0 ≤ max (a + b * scoreVar s l e p) 0 := le_max_right _ _
  rw [Real.norm_of_nonneg (mul_nonneg hmax_nn hρ0), Real.norm_eq_abs]
  have hle : max (a + b * scoreVar s l e p) 0 ≤ |a| + |b| * |scoreVar s l e p| := by
    refine max_le ?_ (by positivity)
    calc a + b * scoreVar s l e p ≤ |a + b * scoreVar s l e p| := le_abs_self _
      _ ≤ |a| + |b * scoreVar s l e p| := abs_add_le _ _
      _ = |a| + |b| * |scoreVar s l e p| := by rw [abs_mul]
  calc max (a + b * scoreVar s l e p) 0 * mixDensity q s l p
      ≤ (|a| + |b| * |scoreVar s l e p|) * mixDensity q s l p :=
        mul_le_mul_of_nonneg_right hle hρ0
    _ = |a| * mixDensity q s l p +
          |b| * |scoreVar s l e p * mixDensity q s l p| := by
        rw [abs_mul, abs_of_nonneg hρ0]
        ring

/-- Marginalization and Fubini reduction of the `q`-dimensional positive-part score expectation
to the 1D score density integral:
`∫_{(0, ∞) × ℝ^q} max(a + b H_e(t, z), 0) exp(-t) p_{s l²}(t, z) dt dz = ∫_ℝ max(a + b h, 0) scoreDensity(h) dh`. -/
theorem integral_posPart_scoreVar_eq_scoreDensity {q : ℕ} {s l : ℝ}
    (hs : 0 < s) (hl : 0 < l) {e : Euc q} (he : ‖e‖ = 1) (a b : ℝ) :
    ∫ p, max (a + b * scoreVar s l e p) 0 * mixDensity q s l p ∂(mixBaseMeasure q) =
      ∫ h : ℝ, max (a + b * h) 0 * scoreDensity h := by
  have hint := integrable_posPart_scoreVar_mixDensity hs hl e a b
  unfold mixBaseMeasure
  rw [integral_prod _ hint]
  have h_marg : ∫ t in Ioi (0 : ℝ),
      (∫ z : Euc q, max (a + b * scoreVar s l e (t, z)) 0 * mixDensity q s l (t, z)) =
      ∫ t in Ioi (0 : ℝ),
        (∫ h : ℝ, Real.exp (-t) * (max (a + b * h) 0 * condScoreDensity t h)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [mem_Ioi] at ht
    unfold scoreVar mixDensity
    dsimp only
    have hpull : (fun z : Euc q =>
        max (a + b * (⟪e, z⟫ / (2 * l * Real.sqrt s * t))) 0 *
          (Real.exp (-t) * gaussKernel q (s * l ^ 2) t z)) =
        fun z : Euc q => Real.exp (-t) *
          (max (a + b * (⟪e, z⟫ / (2 * l * Real.sqrt s * t))) 0 *
            gaussKernel q (s * l ^ 2) t z) := by
      ext z; ring
    rw [hpull, integral_const_mul,
      (integral_score_comp_gaussKernel hs hl ht he (fun h => max (a + b * h) 0)).2,
      ← integral_const_mul]
  rw [h_marg]
  let F2 : ℝ × ℝ → ℝ := fun th =>
    Real.exp (-th.1) * (max (a + b * th.2) 0 * condScoreDensity th.1 th.2)
  let μ1 : Measure ℝ := volume.restrict (Ioi 0)
  have hF2_cont : ContinuousOn F2 (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) := by
    intro th ⟨hth, _⟩
    rw [mem_Ioi] at hth
    unfold F2 condScoreDensity
    refine ContinuousAt.continuousWithinAt ?_
    refine (Real.continuous_exp.continuousAt.comp continuousAt_fst.neg).mul ?_
    refine ((continuousAt_const.add (continuousAt_const.mul continuousAt_snd)).max
      continuousAt_const).mul ?_
    refine (Real.continuous_sqrt.continuousAt.comp
      (continuousAt_fst.div_const Real.pi)).mul ?_
    exact Real.continuous_exp.continuousAt.comp
      ((continuousAt_fst.neg).mul (continuousAt_snd.pow 2))
  have hμ1_prod : μ1.prod (volume : Measure ℝ) =
      (volume : Measure (ℝ × ℝ)).restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) := by
    simp only [μ1]
    rw [Measure.volume_eq_prod, Measure.restrict_prod_eq_prod_univ]
  have hF2_aesm : AEStronglyMeasurable F2 (μ1.prod (volume : Measure ℝ)) := by
    rw [hμ1_prod]
    exact hF2_cont.aestronglyMeasurable (measurableSet_Ioi.prod MeasurableSet.univ)
  have hF2_int : Integrable F2 (μ1.prod (volume : Measure ℝ)) := by
    refine ⟨hF2_aesm, ?_⟩
    have hmeas_F2 : AEMeasurable (fun th => ENNReal.ofReal ‖F2 th‖)
        (μ1.prod (volume : Measure ℝ)) :=
      ENNReal.measurable_ofReal.comp_aemeasurable hF2_aesm.norm.aemeasurable
    rw [hasFiniteIntegral_iff_norm, lintegral_prod_symm _ hmeas_F2]
    have h_inner_h : ∀ h : ℝ,
        ∫⁻ t, ENNReal.ofReal ‖F2 (t, h)‖ ∂μ1 =
          ENNReal.ofReal (max (a + b * h) 0 * scoreDensity h) := by
      intro h
      have h_eq : (fun t : ℝ => ENNReal.ofReal ‖F2 (t, h)‖) =ᵐ[μ1]
          fun t : ℝ => ENNReal.ofReal
            (max (a + b * h) 0 * (Real.exp (-t) * condScoreDensity t h)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        rw [mem_Ioi] at ht
        unfold F2 condScoreDensity
        have hnn : 0 ≤ Real.exp (-t) *
            (max (a + b * h) 0 * (Real.sqrt (t / Real.pi) * Real.exp (-t * h ^ 2))) := by
          have h1 : 0 ≤ max (a + b * h) 0 := le_max_right _ _
          positivity
        rw [Real.norm_of_nonneg hnn]
        congr 1
        ring
      rw [lintegral_congr_ae h_eq,
        ← ofReal_integral_eq_lintegral_ofReal
          ((integrableOn_exp_neg_mul_condScoreDensity h).const_mul (max (a + b * h) 0)),
        integral_const_mul, integral_exp_neg_mul_condScoreDensity h]
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [mem_Ioi] at ht
      unfold condScoreDensity
      have h1 : 0 ≤ max (a + b * h) 0 := le_max_right _ _
      positivity
    simp_rw [h_inner_h]
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_posPart_scoreDensity a b)
      (ae_of_all _ fun h => mul_nonneg (le_max_right _ _) (scoreDensity_nonneg h))]
    exact ENNReal.ofReal_lt_top
  change (∫ t, (∫ h : ℝ, F2 (t, h)) ∂μ1) = _
  rw [← integral_prod F2 hF2_int, integral_prod_symm F2 hF2_int]
  have hcongr_h : (fun h : ℝ => ∫ t, F2 (t, h) ∂μ1) =
      fun h : ℝ => max (a + b * h) 0 * scoreDensity h := by
    ext h
    unfold F2
    have hpull : (fun t : ℝ => Real.exp (-t) * (max (a + b * h) 0 * condScoreDensity t h)) =
        fun t : ℝ => max (a + b * h) 0 * (Real.exp (-t) * condScoreDensity t h) := by
      ext t; ring
    rw [hpull, integral_const_mul, integral_exp_neg_mul_condScoreDensity h]
  rw [hcongr_h]

/-- Full `q`-dimensional positive-part expectation of the joint Gaussian mixture score:
for any unit vector `e ∈ ℝ^q` and `a, b ∈ ℝ`,
`∫_{(0, ∞) × ℝ^q} max(a + b H_e(t, z), 0) exp(-t) p_{s l²}(t, z) dt dz = (a + √(a² + b²)) / 2`. -/
theorem integral_posPart_scoreVar_mixDensity {q : ℕ} {s l : ℝ}
    (hs : 0 < s) (hl : 0 < l) {e : Euc q} (he : ‖e‖ = 1) (a b : ℝ) :
    ∫ p, max (a + b * scoreVar s l e p) 0 * mixDensity q s l p ∂(mixBaseMeasure q) =
      (a + Real.sqrt (a ^ 2 + b ^ 2)) / 2 := by
  rw [integral_posPart_scoreVar_eq_scoreDensity hs hl he a b, integral_posPart_scoreDensity a b]

end Stacks.Joint
end