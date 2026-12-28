-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
namespace Stacks.Tangent

theorem moment_weight (P Q F G : ℝ) (hp : (P = 691 ∧ Q = 52) ∨ (P = 610 ∧ Q = 74))
    (hf : 0 ≤ F) (hg : 0 ≤ G) :
    (5.5192 * F + Real.sqrt (Q * F ^ 2 + 4 * P * F * G)) / 2 ≤ 14.9 * (F + G) := by
  have hrad : 0 ≤ Q * F ^ 2 + 4 * P * F * G := by
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> positivity
  have hlin : 0 ≤ (29.8 - 5.5192) * F + 29.8 * G := by
    positivity
  have hsq :
      Q * F ^ 2 + 4 * P * F * G ≤
        ((29.8 - 5.5192) * F + 29.8 * G) ^ 2 := by
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · nlinarith only [
        sq_nonneg (23 * F - 29 * G),
        sq_nonneg F, sq_nonneg G, mul_nonneg hf hg]
    · nlinarith only [
        sq_nonneg (22 * F - 23 * G),
        sq_nonneg F, sq_nonneg G, mul_nonneg hf hg]
  have hsqrt :
      Real.sqrt (Q * F ^ 2 + 4 * P * F * G) ≤
        (29.8 - 5.5192) * F + 29.8 * G := by
    by_contra h
    have hlt :
        (29.8 - 5.5192) * F + 29.8 * G <
          Real.sqrt (Q * F ^ 2 + 4 * P * F * G) :=
      lt_of_not_ge h
    have hsum :
        0 < Real.sqrt (Q * F ^ 2 + 4 * P * F * G) +
          ((29.8 - 5.5192) * F + 29.8 * G) := by
      linarith only [hlt, hlin]
    have hprod := mul_pos (sub_pos.mpr hlt) hsum
    have hsqrt_sq := Real.sq_sqrt hrad
    nlinarith only [hsq, hsqrt_sq, hprod]
  linarith only [hsqrt]

end Stacks.Tangent
end
