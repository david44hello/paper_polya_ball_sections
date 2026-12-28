-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.SmoothModels

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Packets Stacks.Patch.Spectrum Metric
open scoped RealInnerProductSpace ENNReal
namespace Stacks.Short
variable {d : ℕ} {D : Set (Euc d)} {k : ℝ} (S : Patch.Spectrum D k)

def mirrorPhase (v : Euc d) (t : ℝ) :=
  ∫ ξ in closedBall (0 : Euc d) t, (1 - Real.cos ⟪v,ξ⟫) / (2*π)^d

theorem power_gap (m : ℕ) {s t : ℝ} (hs : 0 ≤ s) (ht : s ≤ t) :
    t^m - s^m ≤ m * t^(m-1) * (t-s) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hp := hs.trans ht
    rw [Nat.add_sub_cancel,Nat.cast_succ]
    rcases m with _|m
    · simp
    rw [Nat.add_sub_cancel,Nat.cast_succ] at ih
    have h₁ := mul_le_mul_of_nonneg_left ih hp
    have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs ht (m+1)) (sub_nonneg.mpr ht)
    push_cast
    simp only [pow_succ t (m+1),pow_succ s (m+1),pow_succ t m,pow_succ s m] at *
    linarith only [h₁,h₂]

theorem phase_increment (v : Euc d) {s t : ℝ} (hs : 0 ≤ s) (ht : s ≤ t) :
    mirrorPhase v t - mirrorPhase v s ≤
      2 * Stretch.c d * (d * t^(d-1) * (t-s)) := by
  let f := fun ξ : Euc d => (1 - Real.cos ⟪v,ξ⟫) / (2*π)^d
  let E := closedBall (0 : Euc d) t \ closedBall 0 s
  have hc : Continuous f := by unfold f;fun_prop
  have hi : IntegrableOn f (closedBall 0 t) := hc.continuousOn.integrableOn_compact
    (isCompact_closedBall _ _)
  have h₁ := setIntegral_sdiff isClosed_closedBall.measurableSet hi (closedBall_subset_closedBall ht)
  have h₂ : IntegrableOn (fun _ : Euc d => 2 / (2*π)^d) (closedBall 0 t) :=
    integrableOn_const isBounded_closedBall.measure_lt_top.ne
  have h₃ := setIntegral_sdiff isClosed_closedBall.measurableSet h₂ (closedBall_subset_closedBall ht)
  unfold mirrorPhase
  rw [← h₁]
  have hl : (∫ ξ in E, f ξ) ≤ ∫ _ in E, 2 / (2*π)^d := by
    refine integral_mono (hi.mono_set sdiff_subset) (h₂.mono_set sdiff_subset) fun ξ => ?_
    exact div_le_div_of_nonneg_right (by linarith [Real.neg_one_le_cos ⟪v,ξ⟫]) (by positivity)
  refine hl.trans ?_
  unfold E
  rw [h₃,setIntegral_const,setIntegral_const,Measure.addHaar_real_closedBall volume _ (hs.trans ht),
    Measure.addHaar_real_closedBall volume _ hs,finrank_euclideanSpace_fin,smul_eq_mul,smul_eq_mul]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (power_gap d hs ht)
    (mul_nonneg zero_le_two (Stretch.c_pos d).le))
  change t^d * unitBallVol d * _ - s^d * unitBallVol d * _ = _
  unfold Stretch.c
  ring

end Stacks.Short
