-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.Envelope
public import Stacks.Selection

@[expose] public noncomputable section
open Drum
namespace Stacks.Domain

variable {A B U : Domain} {k a b C η : ℝ}

/-- Section B7. Cancellation of the two gamma quotients in the leading
and the next residual moments. -/
theorem two_moments (hp : 2 ≤ A.dim) (hs : U.Separated A B)
    (hk : 0 < k) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : A.Envelope k a b) (hu : B.UpperAt ((A.dim:ℝ)/2-1) (k^2) C) :
    U.size - (a * (B.size - B.loss (U.time k)) +
      b * (C * ((U.dim:ℝ)/A.dim) * B.size / k^2)) ≤ U.deficit k := by
  unfold Domain.deficit
  refine sub_le_sub_left ((div_le_iff₀ (mul_pos (weylConst_pos le_rfl U.dim)
    (pow_pos hk U.dim))).mpr ?_) _
  apply (envelope_sum hs hk h).trans
  have hdim := hs.1.1
  have htime : U.time k = ((A.dim:ℝ)+B.dim)/(12*k^2) := by
    unfold time
    rw [hdim, Nat.cast_add]
  have hfirst := mul_le_mul_of_nonneg_left (B.residual_main hp hk)
    (weylConst_pos le_rfl A.dim).le
  rw [← mul_assoc, ← mul_assoc, weyl_compose, ← hdim, ← htime] at hfirst
  have hsecond := residual_second hp hk hu
  rw [← Nat.cast_add, ← hdim] at hsecond
  rw [mul_add, mul_left_comm (weylConst 0 A.dim) a,
    mul_left_comm (weylConst 0 A.dim) b]
  refine (add_le_add (mul_le_mul_of_nonneg_left hfirst ha)
    (mul_le_mul_of_nonneg_left hsecond hb)).trans_eq ?_
  ring

/-- Comparison in the second factor's direction. A coarse exponential
constant suffices, including when the lower order is zero. -/
theorem reverse_estimate (hp : 2 ≤ A.dim) (hs : U.Separated A B)
    (hk : 0 < k) (hη : 0 ≤ η) (h : A.NearBound k η)
    (hu : B.UpperAt ((A.dim:ℝ)/2-1) (k^2) (Real.exp 1)) :
    A.size * B.loss (U.time k) - 34 * η * (B.size * A.loss (U.time k)) ≤
      U.deficit k := by
  have hD := (A.loss_bounds (U.time_pos hk).le).1
  have hE := (B.loss_bounds (U.time_pos hk).le).1
  have hA := A.size_pos
  have hB := B.size_pos
  have hp' : (2:ℝ) ≤ A.dim := by exact_mod_cast hp
  have hp0 : (0:ℝ) < A.dim := by linarith
  have hd : (0:ℝ) < U.dim := by exact_mod_cast U.hd
  apply le_trans _ (two_moments hp hs hk (by positivity) (by positivity)
    (near_envelope U hk hη h) hu)
  have hcoef : 6 * (A.dim + 2) / (U.dim:ℝ) * (Real.exp 1 * ((U.dim:ℝ)/A.dim)) ≤ 33 := by
    rw [show 6 * (A.dim + 2) / (U.dim:ℝ) * (Real.exp 1 * ((U.dim:ℝ)/A.dim)) =
      6 * (A.dim + 2) * Real.exp 1 / (A.dim:ℝ) by field_simp]
    rw [div_le_iff₀ hp0]
    nlinarith [Real.exp_one_lt_d9]
  rw [hs.2.1, show η * A.loss (U.time k) * (6 * (A.dim + 2) / (U.dim:ℝ)) * k^2 *
      (Real.exp 1 * ((U.dim:ℝ)/A.dim) * B.size / k^2) =
      6 * (A.dim + 2) / (U.dim:ℝ) * (Real.exp 1 * ((U.dim:ℝ)/A.dim)) *
        (η * A.loss (U.time k) * B.size) by field_simp]
  linarith only [mul_le_mul_of_nonneg_right hcoef
    (show 0 ≤ η * A.loss (U.time k) * B.size by positivity),
    mul_nonneg (mul_nonneg hη hD) hE]

/-- Proposition B5.1 with the factor at the product time. -/
def Comparison (U A B : Domain) (k : ℝ) : Prop :=
  Selection.Balance U.dim (A.fraction (U.time k)) (B.fraction (U.time k)) (U.relative k)

/-- Weakening 14.9 to 15 needs only the range of the normalized loss. -/
theorem loss_direction (hs : U.Separated A B) (hk : 0 < k)
    (hb : U.Comparison A B k) :
    B.size * A.loss (U.time k) - 15 * (A.size * B.loss (U.time k)) ≤ U.deficit k := by
  let x := A.fraction (U.time k)
  let y := B.fraction (U.time k)
  have hx : 0 ≤ x := div_nonneg (A.loss_bounds (U.time_pos hk).le).1 A.size_pos.le
  have hy : 0 ≤ y := div_nonneg (B.loss_bounds (U.time_pos hk).le).1 B.size_pos.le
  have hx' : x ≤ 1 := (div_le_one A.size_pos).mpr (A.loss_bounds (U.time_pos hk).le).2
  have hd : (2:ℝ) ≤ U.dim := by
    exact_mod_cast (show 2 ≤ U.dim by have := A.hd; have := B.hd; have := hs.1.1; omega)
  have hr : (1-x)*U.dim/((U.dim:ℝ)-x) ≤ 1 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hh : x - 15*y ≤ U.relative k := by
    apply le_trans _ hb
    exact sub_le_sub_left (mul_le_mul_of_nonneg_right (by linarith) hy) x
  have hscaled := (le_div_iff₀ U.size_pos).mp hh
  rw [hs.2.1] at hscaled
  apply le_trans _ hscaled
  have ha := A.size_pos
  have hb' := B.size_pos
  dsimp [x,y,fraction]
  field_simp
  linarith

/-- The line branch of Lemma B7.1 is used only for a factor of dimension one. -/
def LineStep (U A : Domain) (k : ℝ) : Prop :=
  A.loss (U.time k) / A.size / 10 ≤ U.relative k

theorem line_direction (hs : U.Separated A B) (hl : U.LineStep A k) :
    B.size * A.loss (U.time k) / 10 ≤ U.deficit k := by
  have h := (le_div_iff₀ U.size_pos).mp hl
  rw [hs.2.1] at h
  apply le_trans _ h
  have ha := A.size_pos
  field_simp
  linarith

/-- Both stability constants from the forward and reverse moment estimates.
The disjunction distinguishes a line from the higher-dimensional case. -/
theorem stability_constants {X Y δ : ℝ} (hY : 0 ≤ Y)
    (hu : X - 15*Y ≤ δ ∨ X/10 ≤ δ)
    (hr : Y - 34 * η * X ≤ δ) :
    (η = 0 → (X+Y)/17 ≤ δ) ∧ (η = 1/2000 → (X+Y)/24 ≤ δ) := by
  constructor
  · rintro rfl
    rcases hu with hu | hu <;> linarith
  · rintro rfl
    rcases hu with hu | hu <;> linarith

end Stacks.Domain
