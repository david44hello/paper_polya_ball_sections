-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.MicroTemporal

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Metric
open scoped ContDiff RealInnerProductSpace FourierTransform
namespace Stacks.Micro
variable {d : ℕ} {ψ : ℝ → ℝ} {A C δ l τ : ℝ}

/-- Every normalized time frequency outside the closed bands has
a neighborhood at positive distance from both temporal signs. -/
def separatedTime (δ τ : ℝ) :=
  ∀ z ∈ Icc (1/2 : ℝ) 2, δ ≤ |τ-z| ∧ δ ≤ |τ+z|

theorem time_margin (h : |τ| ∉ Icc (1/2 : ℝ) 2) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ ball τ δ, separatedTime δ u := by
  rw [mem_Icc,not_and_or,not_le,not_le] at h
  rcases h with h|h
  · let δ := (1/2-|τ|)/2
    refine ⟨δ,half_pos (sub_pos.mpr h),?_⟩
    intro u hu z hz
    rw [mem_ball,Real.dist_eq] at hu
    have h₁ := (abs_le.mp hu.le)
    have h₂ := abs_le.mp (le_refl |τ|)
    unfold δ at *
    constructor <;> linarith [hz.1,le_abs_self (u+z),neg_le_abs (u-z)]
  let δ := (|τ|-2)/2
  refine ⟨δ,half_pos (sub_pos.mpr h),?_⟩
  intro u hu z hz
  rw [mem_ball,Real.dist_eq] at hu
  have h₁ := abs_le.mp hu.le
  unfold δ at *
  rcases le_total 0 τ with ht|ht
  · rw [abs_of_nonneg ht] at *
    constructor <;> linarith [hz.1,hz.2,le_abs_self (u-z),le_abs_self (u+z)]
  rw [abs_of_nonpos ht] at *
  constructor <;> linarith [hz.1,hz.2,neg_le_abs (u-z),neg_le_abs (u+z)]

theorem tone_decay (h : Weight ψ) (hδ : 0 < δ) :
    ∃ B : ℝ, 0 < B ∧ ∀ A l τ : ℝ, 0 < A → l ∈ Icc (A/2) (2*A) →
    separatedTime δ τ → A^2 * ‖toneFT ψ A l τ‖ ≤ B := by
  obtain ⟨C,hC,hh⟩ := timeFT_decay h
  refine ⟨C/δ^2,by positivity,?_⟩
  intro A l τ ha hl ht
  have hi : l/A ∈ Icc (1/2:ℝ) 2 :=
    ⟨(le_div_iff₀ ha).mpr (by linarith [hl.1]),(div_le_iff₀ ha).mpr hl.2⟩
  have he (s z : ℝ) (hs : δ ≤ |z|) (hz : A*z = s) :
      A^2 * ‖timeFT ψ s‖ ≤ C/δ^2 := by
    rw [le_div_iff₀ (by positivity : 0 < δ^2),mul_right_comm,← mul_pow]
    have hb : (A*δ)^2 ≤ s^2 := by
      rw [← hz,mul_pow,mul_pow]
      exact mul_le_mul_of_nonneg_left (by simpa only [sq_abs] using pow_le_pow_left₀ hδ.le hs 2)
        (sq_nonneg A)
    exact (mul_le_mul_of_nonneg_right hb (norm_nonneg _)).trans (hh _)
  have hp := he (A*τ-l) _ (ht _ hi).1 (by field_simp)
  have hm := he (A*τ+l) _ (ht _ hi).2 (by field_simp)
  rw [toneFT_eq h,norm_div,Complex.norm_ofNat]
  linarith only [hp,hm,mul_le_mul_of_nonneg_left
    (norm_add_le (timeFT ψ (A*τ-l)) (timeFT ψ (A*τ+l))) (sq_nonneg A)]

end Stacks.Micro
