-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.EdgeRadial

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum
namespace Stacks.Edges
variable {d : ℕ} {μ : Measure ℝ} {H : Euc d → ℝ} {a T q b : ℝ}

def loss (μ : Measure ℝ) (H : Euc d → ℝ) (f : ℝ → ℝ) :=
  (∫ s, f s ∂μ) - (∫ ξ, H ξ * f ‖ξ‖)

namespace Band
variable (B : Band)

def change (b T q s : ℝ) := B.K.smooth T q s - B.K.smooth b q s

def tailProfile (b T s : ℝ) := B.K.tail (T*s) - B.K.tail (b*s)
def guardProfile (T s : ℝ) := B.K.guard (T*s)
def edges (F : ℝ → ℝ) (q s : ℝ) := F (s-q) + F (-s-q)

theorem change_eq (b T q : ℝ) : B.change b T q = edges (B.tailProfile b T) q := by
  funext s
  unfold change Kernel.smooth tailProfile edges
  ring

theorem envelope_eq (T q : ℝ) : B.K.envelope T q = edges (B.guardProfile T) q := rfl

theorem sharpen (hd : 1 ≤ d) (hq : 0 < q) (hb : 0 < b) (ht : b ≤ T)
    (h₁ : 1 ≤ b*q) (hc : Continuous H) (ha : ∀ ξ, |H ξ| ≤ a)
    (hs : Agree μ H (B.R*b)) (hv : B.K.Valid T q μ) :
    |μ.real (Icc (-q) q) - ∫ ξ in Metric.closedBall 0 q, H ξ| ≤
      |loss μ H (B.change b T q)| + |loss μ H (B.K.envelope T q)| +
        price B d T * a * q^(d-1) := by
  have hp := hb.trans_le ht
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_right ht hq.le)
  have hr := B.rapid_envelope hq hp h₂
  obtain ⟨hi,he⟩ := hs _ (B.smooth_test hq.le hb) (B.rapid_smooth hq hb h₁)
  have hA := (abs_nonneg _).trans (ha 0)
  have hg : loss μ H (B.change b T q) = loss μ H (B.K.smooth T q) := by
    unfold loss change
    simp only [mul_sub]
    rw [integral_sub hv.1 hi,
      integral_sub ((B.rapid_smooth hq hp h₂).weighted hd hc ha)
        ((B.rapid_smooth hq hb h₁).weighted hd hc ha),he]
    ring
  have h₃ := Kernel.desmooth hq.le hp hv
  have h₄ := model_error B hd hq hp h₂ hc ha
  have h₅ := integral_mono (hr.weighted hd hc ha) ((hr.radial hd).const_mul a) fun ξ =>
    mul_le_mul_of_nonneg_right ((le_abs_self _).trans (ha ξ)) (B.K.envelope_nonneg _ _ _)
  have h₆ := model_bound (H := fun _ : Euc d => a) hd continuous_const
    (fun _ => (abs_of_nonneg hA).le) hr (B.K.envelope_nonneg _ _)
  have h₇ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (B.envelope_power hq hp h₂ (d-1)).2 (show 0 ≤ d * unitBallVol d from
      mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg)) hA
  have hh : 2*(∫ ξ : Euc d, a * B.K.envelope T q ‖ξ‖) ≤ price B d T * a * q^(d-1) := by
    refine (mul_le_mul_of_nonneg_left (h₆.trans h₇) zero_le_two).trans_eq ?_
    unfold price
    ring
  rw [hg]
  unfold loss
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp h₃,abs_le.mp h₄,h₅,hh,
    le_abs_self ((∫ s, B.K.smooth T q s ∂μ) - ∫ ξ, H ξ * B.K.smooth T q ‖ξ‖),
    neg_le_abs ((∫ s, B.K.smooth T q s ∂μ) - ∫ ξ, H ξ * B.K.smooth T q ‖ξ‖),
    le_abs_self ((∫ s, B.K.envelope T q s ∂μ) - ∫ ξ, H ξ * B.K.envelope T q ‖ξ‖)]

end Band
end Stacks.Edges
