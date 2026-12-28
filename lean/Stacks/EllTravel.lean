-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.EllLength

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real
open scoped RealInnerProductSpace
namespace Stacks.Billiard

variable {d : ℕ}
variable (T : Shape d) (p : State d)

variable {T p}
namespace Valid
variable (h : Valid T p)
include h

/-- Before the positive root the whole open ray segment is interior.
The same factorization shows that every later point is exterior. -/
theorem side (t : ℝ) (ht : 0 < t) :
    ‖p.1 + t • T p.2‖ < 1 ↔ t < time T p := by
  let B := slope T p
  let A := speed2 T p
  have hp : 0 < A := speed_pos h.1
  have hb : 0 ≤ Real.sqrt (discr T p) + B := by
    rcases h.2 with h₁|⟨h₁,_⟩
    · have he : B^2 ≤ discr T p :=
        le_add_of_nonneg_right (mul_nonneg (by nlinarith [norm_nonneg p.1]) hp.le)
      linarith [neg_le_abs B,Real.sqrt_le_sqrt he,Real.sqrt_sq_eq_abs B]
    have he : discr T p = B^2 := by simp [discr,h₁,B]
    rw [he,Real.sqrt_sq_eq_abs]
    linarith [neg_le_abs B]
  have hroot : time T p * A = Real.sqrt (discr T p) - B := div_mul_cancel₀ _ hp.ne'
  have he : ‖p.1 + t • T p.2‖^2 - 1 =
      (t - time T p) * (t*A + Real.sqrt (discr T p) + B) := by
    rw [norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    change ‖p.1‖^2 + 2*(t*B) + t^2*A - 1 = _
    apply mul_right_cancel₀ hp.ne'
    have hh : Real.sqrt (discr T p)^2 = B^2 + (1-‖p.1‖^2)*A :=
      Real.sq_sqrt h.discriminant.le
    linear_combination hh + (t*A + Real.sqrt (discr T p) + B) * hroot
  have hn : 0 < t*A + Real.sqrt (discr T p) + B := by linarith [mul_pos ht hp]
  rw [← sq_lt_sq₀ (norm_nonneg _) zero_le_one,one_pow,← sub_neg,he,
    ← zero_mul (t*A + Real.sqrt (discr T p) + B),mul_lt_mul_iff_left₀ hn,sub_neg]

theorem unique_time {t : ℝ} (ht : 0 < t) (hw : ‖p.1 + t • T p.2‖ = 1) :
    t = time T p := by
  have h₁ : time T p ≤ t := le_of_not_gt fun hn => ((h.side t ht).mpr hn).ne hw
  have hp := h.travel
  have he (s : ℝ) : ‖p.1 + s • T p.2‖^2 =
      ‖p.1‖^2 + 2*(s*slope T p) + s^2*speed2 T p := by
    rw [norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs];rfl
  have h₂ := he t
  have h₃ := he (time T p)
  rw [hw] at h₂
  rw [show ‖p.1 + time T p • T p.2‖ = 1 from h.wall] at h₃
  have h₄ : time T p * speed2 T p = Real.sqrt (discr T p) - slope T p :=
    div_mul_cancel₀ _ (speed_pos h.1).ne'
  have h₅ : (t - time T p) * ((t - time T p) * speed2 T p + 2 * Real.sqrt (discr T p)) = 0 := by
    linear_combination h₃ - h₂ - 2 * (t - time T p) * h₄
  have h₆ := mul_nonneg (sub_nonneg.mpr h₁) (speed_pos (T := T) h.1).le
  exact sub_eq_zero.mp ((mul_eq_zero.mp h₅).resolve_right
    (by linarith [Real.sqrt_pos.mpr h.discriminant]))

end Valid
end Stacks.Billiard
