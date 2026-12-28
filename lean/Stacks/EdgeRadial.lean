-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.EdgeMoment
public import Stacks.Core

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum

namespace Stacks.Edges

variable {d : ℕ} {H : Euc d → ℝ} {b k A : ℝ}

/-- The local equality of cosine traces, expressed on even frequency tests.
The Fourier transform convention is exp(-2π i s t). -/
def Agree (μ : Measure ℝ) (H : Euc d → ℝ) (R : ℝ) : Prop :=
  ∀ f : ℝ → ℝ, Test f R → Rapid f → Integrable f μ ∧
    (∫ s, f s ∂μ) = ∫ ξ, H ξ * f ‖ξ‖

theorem Rapid.radial {f : ℝ → ℝ} (hf : Rapid f) (hd : 1 ≤ d) :
    Integrable (fun ξ : Euc d => f ‖ξ‖) := by
  have : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  rw [integrable_fun_norm_addHaar volume (f := f),finrank_euclideanSpace_fin]
  apply ((hf (d-1)).integrableOn (s := Ioi 0)).congr
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0:ℝ)))] with s hs
  rw [abs_of_pos (mem_Ioi.mp hs),smul_eq_mul]

theorem Rapid.weighted {f : ℝ → ℝ} (hf : Rapid f) (hd : 1 ≤ d)
    (hc : Continuous H) (hp : ∀ ξ, |H ξ| ≤ A) :
    Integrable (fun ξ => H ξ * f ‖ξ‖) :=
  (hf.radial hd).bdd_mul hc.aestronglyMeasurable
    (.of_forall fun ξ => by rw [Real.norm_eq_abs];exact hp _)

theorem model_bound (hd : 1 ≤ d) (hc : Continuous H) (hp : ∀ ξ, |H ξ| ≤ A)
    {f : ℝ → ℝ} (hf : Rapid f) (hf' : ∀ s, 0 ≤ f s) :
    (∫ ξ, H ξ * f ‖ξ‖) ≤ A * (d * unitBallVol d * ∫ s, |s|^(d-1) * f s) := by
  have : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  have ha := (abs_nonneg _).trans (hp 0)
  have h₁ : (∫ ξ, H ξ * f ‖ξ‖) ≤ ∫ ξ : Euc d, A * f ‖ξ‖ :=
    integral_mono (hf.weighted hd hc hp) ((hf.radial hd).const_mul A)
      fun ξ => mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hp ξ)) (hf' _)
  rw [integral_const_mul,integral_fun_norm_addHaar volume f,finrank_euclideanSpace_fin,
    nsmul_eq_mul,smul_eq_mul,← mul_assoc _ (volume.real _)] at h₁
  refine h₁.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (by positivity) ENNReal.toReal_nonneg)) ha)
  have h := setIntegral_le_integral (s := Ioi 0) (hf (d-1)) (.of_forall
    fun s => mul_nonneg (pow_nonneg (abs_nonneg _) _) (hf' s))
  refine le_trans (le_of_eq ?_) h
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  simp only [smul_eq_mul,abs_of_pos (mem_Ioi.mp hx)]

def price (B : Band) (d : ℕ) (b : ℝ) :=
  4 * d * unitBallVol d * B.weight (d-1) / b

theorem price_nonneg (B : Band) (d : ℕ) (hb : 0 < b) : 0 ≤ price B d b :=
  div_nonneg (mul_nonneg (mul_nonneg (by positivity) ENNReal.toReal_nonneg)
    (B.weight_nonneg _)) hb.le

theorem model_error (B : Band) (hd : 1 ≤ d) (hk : 0 < k) (hb : 0 < b) (hl : 1 ≤ b*k)
    (hc : Continuous H) (hp : ∀ ξ, |H ξ| ≤ A) :
    |(∫ ξ in Metric.closedBall (0 : Euc d) k, H ξ) -
      ∫ ξ, H ξ * B.K.smooth b k ‖ξ‖| ≤ ∫ ξ : Euc d, A * B.K.envelope b k ‖ξ‖ := by
  have h₁ := (hc.continuousOn.integrableOn_compact (μ := volume) (isCompact_closedBall (0 : Euc d) k)).integrable_indicator
    Metric.isClosed_closedBall.measurableSet
  have h₂ := (B.rapid_smooth hk hb hl).weighted hd hc hp
  rw [← integral_indicator Metric.isClosed_closedBall.measurableSet,← integral_sub h₁ h₂]
  refine abs_integral_le_integral_abs.trans (integral_mono (h₁.sub h₂).abs
    (((B.rapid_envelope hk hb hl).radial hd).const_mul _) fun ξ => ?_)
  have he : (Metric.closedBall (0 : Euc d) k).indicator H ξ =
      H ξ * (Icc (-k) k).indicator (1 : ℝ → ℝ) ‖ξ‖ := by
    have hl' : -k ≤ ‖ξ‖ := by linarith [norm_nonneg ξ]
    simp [indicator,Metric.mem_closedBall,hl']
  rw [he,← mul_sub,abs_mul]
  exact mul_le_mul (hp ξ) (B.K.bound hk.le hb _) (abs_nonneg _) ((abs_nonneg _).trans (hp ξ))

theorem sharp (B : Band) (hd : 1 ≤ d) (hk : 0 < k) (hb : 0 < b) (hl : 1 ≤ b*k)
    {μ : Measure ℝ} (h : Agree μ H (B.R*b)) (hc : Continuous H) (hp : ∀ ξ, |H ξ| ≤ A) :
    |μ.real (Icc (-k) k) - ∫ ξ in Metric.closedBall (0 : Euc d) k, H ξ| ≤
      price B d b * A * k^(d-1) := by
  have ha := (abs_nonneg _).trans (hp 0)
  have hr := B.rapid_envelope hk hb hl
  obtain ⟨hs,es⟩ := h _ (B.smooth_test hk.le hb) (B.rapid_smooth hk hb hl)
  obtain ⟨he,ee⟩ := h _ (B.envelope_test hb k) hr
  have h₁ := Kernel.desmooth (K := B.K) hk.le hb (μ := μ) ⟨hs,he⟩
  rw [es,ee] at h₁
  have h₂ := model_error B hd hk hb hl hc hp
  rw [abs_sub_comm] at h₂
  have hi := hr.weighted hd hc hp
  have h₃ := integral_mono hi ((hr.radial hd).const_mul A) fun ξ =>
    mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hp ξ)) (B.K.envelope_nonneg _ _ _)
  have h₄ := model_bound (H := fun _ : Euc d => A) hd continuous_const
    (fun _ => (abs_of_nonneg ha).le) hr (B.K.envelope_nonneg _ _)
  have h₅ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (B.envelope_power hk hb hl (d-1)).2 (show 0 ≤ d * unitBallVol d from
      mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg)) ha
  refine (abs_sub_le _ _ _).trans ((add_le_add (h₁.trans (h₃.trans (h₄.trans h₅)))
    (h₂.trans (h₄.trans h₅))).trans_eq ?_)
  unfold price
  ring

end Stacks.Edges
