-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.LocalIteration

@[expose] public noncomputable section
open Drum MeasureTheory Set Filter Topology

namespace Stacks.LocalCount
variable {d : ℕ} {U : Set (Euc d)} {k : ℝ} {S : Patch.Spectrum U k}

def rate (d : ℕ) : ℝ := (1/2) / 2^d
def size (d : ℕ) : ℝ := 32 / rate d
def constant (d : ℕ) : ℝ := 4 * unitBallVol d * size d ^ d

theorem rate_pos (d) : 0 < rate d := by unfold rate; positivity

theorem rate_lt (d) : rate d < 1 := by
  rw [rate,div_lt_iff₀ (by positivity),one_mul]
  exact lt_of_lt_of_le (by norm_num) (one_le_pow₀ (by norm_num))

theorem size_large (d) : 1 ≤ size d := by
  rw [size,le_div_iff₀ (rate_pos d),one_mul]
  linarith [rate_lt d]

theorem constant_pos (d) : 0 < constant d := by
  have hu : 0 < unitBallVol d := ENNReal.toReal_pos (Metric.measure_ball_pos volume _ one_pos).ne'
    Metric.isBounded_ball.measure_lt_top.ne
  have hs := zero_lt_one.trans_le (size_large d)
  unfold constant
  positivity

theorem scale_control (hk : 0 < k) (d n : ℕ) :
    let s := (1/2 : ℝ)^n
    let t := s / (16*k^2)
    let r := size d * k * 2^n
    (1 + t*k^2)^2 ≤ 1+s/4 ∧ 2 ≤ rate d * (t*r^2) ∧
      (rate d)^n * (unitBallVol d * r^d) = s * (unitBallVol d * (size d * k)^d) := by
  intro s t r
  have hs : 0 < s := by unfold s; positivity
  have hs' : s ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h₀ : s * (2:ℝ)^n = 1 := by unfold s; rw [← mul_pow]; norm_num
  refine ⟨?_,?_,?_⟩
  · have he : t*k^2 = s/16 := by unfold t; field_simp
    rw [he]
    nlinarith
  · have hq : rate d * size d = 32 := by rw [size,mul_div_cancel₀ _ (rate_pos _).ne']
    calc
      _ ≤ 2 * (size d * 2^n) :=
        le_mul_of_one_le_right (by norm_num) (one_le_mul_of_one_le_of_one_le
          (size_large d) (one_le_pow₀ (by norm_num)))
      _ = (rate d * size d) * (s * (2:ℝ)^n) * (size d * 2^n) / 16 := by rw [hq,h₀]; ring
      _ = _ := by unfold t r; field_simp
  · have hq : rate d ^ n * ((2:ℝ)^n)^d = s := by
      rw [← pow_mul,Nat.mul_comm,pow_mul,← mul_pow,rate,div_mul_cancel₀ _ (by positivity)]
    unfold r
    rw [mul_pow (size d * k),← hq]
    ring

theorem induction_bound (hs : Step S) (hk : 0 < k) (n : ℕ) :
    Bound S ((1-(1/2)^n) * (constant d * k^d)) (rate d ^ n) := by
  induction n with
  | zero =>
    intro f hf
    simpa using low_le_mass S hf
  | succ n ih =>
    let s := (1/2 : ℝ)^n
    let t := s / (16*k^2)
    let r := size d * k * 2^n
    let B := unitBallVol d * (size d * k)^d
    have hb : 0 ≤ B := by
      have := zero_lt_one.trans_le (size_large d)
      exact mul_nonneg ENNReal.toReal_nonneg (by positivity)
    have he : constant d * k^d = 4*B := by unfold B constant; rw [mul_pow]; ring
    have hp := rate_pos d
    have hl := zero_lt_one.trans_le (size_large d)
    have h₀ : 0 < s := by unfold s; positivity
    have h₁ : s ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hm : 0 ≤ (1-s) * (constant d * k^d) := mul_nonneg (sub_nonneg.mpr h₁)
      (mul_pos (constant_pos d) (pow_pos hk d)).le
    have ht : 0 < t := by unfold t; positivity
    have hr : 0 < r := by unfold r; positivity
    obtain ⟨hA,hC,hB⟩ := scale_control hk d n
    refine (iterate hs ih hm (pow_pos hp n).le ht hr).mono ?_ ?_
    · change (1+t*k^2)^2 * ((1-s) * _ + _) ≤ _
      rw [hB,he,pow_succ (1/2 : ℝ)]
      change _ ≤ (1 - s * (1/2)) * (4 * B)
      apply le_trans (mul_le_mul_of_nonneg_right hA (show 0 ≤ (1-s)*(4*B) + s*B from
        add_nonneg (mul_nonneg (sub_nonneg.mpr h₁) (by positivity)) (by positivity)))
      linarith only [mul_nonneg (sq_nonneg s) hb]
    · rw [div_le_iff₀ (by positivity),pow_succ (rate d),mul_assoc (rate d ^ n)]
      rw [mul_comm _ (rate d ^ n)]
      apply mul_le_mul_of_nonneg_left _ (pow_pos hp _).le
      exact hA.trans ((by linarith : 1+s/4 ≤ 2).trans hC)

theorem estimate (hs : Step S) (hk : 0 < k) {u : Euc d → ℝ} (hu : u ∈ testFunctions U) :
    low S u ≤ constant d * k^d * oneNorm u^2 := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (rate_pos d).le (rate_lt d)
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
    (by norm_num : (1:ℝ)/2 < 1)
  have hv := (((ht.const_sub 1).mul_const (constant d * k^d)).mul_const
    (oneNorm u ^ 2)).add (h.mul_const (mass u))
  simpa using ge_of_tendsto' hv (fun n => induction_bound hs hk n u hu)

end Stacks.LocalCount
