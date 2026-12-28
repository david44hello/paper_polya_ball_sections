-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.StretchStable

@[expose] public section

noncomputable section
namespace Stacks.Stretch

open Drum MeasureTheory Filter Set Topology
open scoped ContDiff ENNReal
open Classical

variable {d : ℕ}

abbrev Coordinates (d : ℕ) := ((Euc (d-2) × ℝ) × ℝ) ≃L[ℝ] Euc d

def OrthonormalCoordinates (e : Coordinates d) : Prop :=
  ∀ w t y, ‖e ((w,t),y)‖^2 = ‖w‖^2 + t^2 + y^2

/-- The usual singular-vector coordinates for the ellipsoid when the
intermediate axes coincide. The coefficients are inverse squared axes. -/
def PrincipalAxes (d : ℕ) : Prop :=
  ∀ x : Test d, x.U = ball d → x.middle = 1 →
    ∃ (e : Coordinates d) (a b c : ℝ), OrthonormalCoordinates e ∧
      0 < a ∧ a ≤ b ∧ b ≤ c ∧
      ∀ w t y, e ((w,t),y) ∈ x.D ↔ b * ‖w‖^2 + a*t^2 + c*y^2 < 1

/-- The separate parallel-ball-section result, in coordinates allowing
an orthogonal change of the last two directions. Empty slices have radius
zero. The center may depend on the height. -/
def ParallelBallBound (d : ℕ) : Prop :=
  ∀ (x : Test d) (e : Coordinates d), OrthonormalCoordinates e →
    ∀ α β : ℝ, α^2 + β^2 = 1 →
    (∀ y : ℝ, ∃ s r : ℝ, 0 ≤ r ∧ ∀ (w : Euc (d-2)) (t : ℝ),
      e ((w,α*t-β*y),β*t+α*y) ∈ x.D ↔ ‖w‖^2 + (t-s)^2 < r^2) → x.Strict

theorem intermediate_direction {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    ∃ α β : ℝ, α^2 + β^2 = 1 ∧ a*α^2 + c*β^2 = b := by
  rcases (hab.trans hbc).eq_or_lt with he | he
  · exact ⟨1, 0, by norm_num, by simp; linarith⟩
  · have hp := sub_pos.mpr he
    refine ⟨√((c-b)/(c-a)), √((b-a)/(c-a)), ?_, ?_⟩ <;>
      rw [Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hbc) hp.le),
        Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hab) hp.le)] <;> field_simp <;> ring

theorem rotated_section {a b c α β : ℝ} (hb : 0 < b) (h : a*α^2 + c*β^2 = b) (y : ℝ) :
    ∃ s r : ℝ, 0 ≤ r ∧ ∀ q : ℝ, 0 ≤ q → ∀ t : ℝ,
      b*q + a*(α*t-β*y)^2 + c*(β*t+α*y)^2 < 1 ↔ q + (t-s)^2 < r^2 := by
  let s := (a-c)*α*β*y / b
  let R := (1 - (a*β^2 + c*α^2)*y^2) / b + s^2
  refine ⟨s, √R, Real.sqrt_nonneg _, fun q hq t => ?_⟩
  have he : b*q + a*(α*t-β*y)^2 + c*(β*t+α*y)^2 - 1 =
      b * (q + (t-s)^2 - R) := by
    unfold R s
    field_simp
    ring_nf
    nlinarith only [congrArg (fun z => z * t^2) h, congrArg (fun z => z * t^2 * b) h]
  rw [← sub_neg, he, ← mul_zero b, mul_lt_mul_iff_of_pos_left hb, sub_neg]
  rcases le_total 0 R with hr | hr
  · rw [Real.sq_sqrt hr]
  · rw [Real.sqrt_eq_zero_of_nonpos hr]
    constructor <;> intro h' <;> nlinarith [sq_nonneg (t-s)]

/-- The middle eigenspace and one vector in the extreme two-plane give
parallel ball sections by completing the square on each translated plane. -/
theorem round_sections (pa : PrincipalAxes d) (pb : ParallelBallBound d) : RoundSections d := by
  intro x hx hm
  obtain ⟨e, a, b, c, hoe, ha, hab, hbc, hform⟩ := pa x hx hm
  obtain ⟨α, β, hu, hv⟩ := intermediate_direction hab hbc
  apply pb x e hoe α β hu
  intro y
  obtain ⟨s, r, hr, h⟩ := rotated_section (ha.trans_le hab) hv y
  refine ⟨s, r, hr, fun w t => ?_⟩
  rw [hform]
  exact h _ (sq_nonneg _) t

end Stacks.Stretch
end
