-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.Means
public import Drum.Proofs.Scale
public import Stacks.Residual
public import Stacks.Gamma

@[expose] public section
noncomputable section

open Drum Real
namespace Stacks.Moment

variable (A : Domain) (q : ℕ)

/-- The total dimension, as a real number in the scale and the exponents. -/
def d : ℝ := (A.dim : ℝ) + q

def x : ℝ := A.fraction (d A q / 12)

def R : ℝ := (1 - x A q) * d A q / (d A q - x A q)

/-- Common coefficient of the spectral sums at unit frequency. -/
def coeff : ℝ := weylConst 0 q / (weylConst 0 (A.dim + q) * A.size)

def M (j : ℝ) : ℝ :=
  coeff A q * ∑ i ∈ A.active 1, A.leftOver 1 i ^ ((q : ℝ) / 2 - j)

/-- The two moments of the transverse chord law, for j = ±1/2. -/
def chord (j : ℝ) : ℝ :=
  Real.Gamma (2 - j) * Real.Gamma (1 + (q : ℝ) / 2) /
    Real.Gamma (1 + (q : ℝ) / 2 - j)

/-- The integral of 1/√r against ρ. -/
def mMinus : ℝ := 8.6 * (3/5) + 4.9 * √2

/-- The integral of √r against ρ. -/
def mPlus : ℝ := 8.6 * (3/5)^5 / 5 + 4.9 / √2

/-- The part of the length independent of the mode, the chord and the scale. -/
def factor : ℝ := √(((q : ℝ) - 1) / (q * (d A q / 12)))

/-- First moment of μ divided by R, with the mixture moments evaluated. -/
def a : ℝ :=
  factor A q * mMinus * (chord q (1/2) * (M A q (1/2) / R A q))

/-- Reciprocal moment of μ divided by R, with the mixture moments evaluated. -/
def b : ℝ :=
  (factor A q)⁻¹ * mPlus * (chord q (-1/2) * (M A q (-1/2) / R A q))

theorem dim_pos : 0 < d A q := by
  have ha : 0 < A.dim := A.hd
  unfold d
  positivity

theorem dim_ge : (q : ℝ) ≤ d A q := by
  unfold d
  simp

theorem x_bounds : 0 ≤ x A q ∧ x A q ≤ 1 := by
  have h := A.loss_bounds (show 0 ≤ d A q / 12 by have := dim_pos A q; positivity)
  exact ⟨div_nonneg h.1 A.size_pos.le, (div_le_one A.size_pos).2 h.2⟩

variable {q}

theorem dim_two (hq : 2 ≤ q) : 2 ≤ d A q :=
  le_trans (by exact_mod_cast hq : (2 : ℝ) ≤ q) (dim_ge A q)

theorem one_sub_x_le (hq : 2 ≤ q) : 1 - x A q ≤ R A q := by
  obtain ⟨hx, hx'⟩ := x_bounds A q
  unfold R
  apply (le_div_iff₀ (by linarith [dim_two A hq])).2
  exact mul_le_mul_of_nonneg_left (sub_le_self _ hx) (sub_nonneg.mpr hx')

/-- At fixed time choose the order large enough for the associated energy
to see the first eigenvalue. A strictly positive residual sum forces a
strict upper bound on the loss, even if there are no active modes at energy one. -/
theorem x_lt_one (q : ℕ) : x A q < 1 := by
  let D := d A q
  have hD : 0 < D := dim_pos A q
  obtain ⟨p, hp⟩ := exists_nat_gt (max 2 (dirichletEig0 A.carrier 0 * D))
  have hp' : 2 ≤ p := by
    have h : (2 : ℝ) ≤ p := (le_max_left _ _).trans hp.le
    exact_mod_cast h
  let E := ((p : ℝ) + A.dim) / D
  have hp₀ : 0 < p := by omega
  have hE : 0 < E := by unfold E; positivity
  have hactive : 0 ∈ A.active E := by
    rw [A.mem_active]
    exact (lt_div_iff₀ hD).mpr ((lt_of_le_of_lt (le_max_right _ _) hp).trans_le
      (le_add_of_nonneg_right (Nat.cast_nonneg _)))
  have hm := A.residual_main hp' (Real.sqrt_pos.mpr hE)
  have he : ((p : ℝ) + A.dim) / (12 * E) = D / 12 := by
    unfold E
    field_simp
  rw [Real.sq_sqrt hE.le, he] at hm
  have hs : 0 < ∑ i ∈ A.active E, A.leftOver E i ^ ((p : ℝ) / 2) :=
    Finset.sum_pos (fun _ hi => Real.rpow_pos_of_pos (A.leftOver_bounds hi).1 _) ⟨0, hactive⟩
  have hw : 0 < weylConst ((p : ℝ) / 2) A.dim * √E ^ (p + A.dim) :=
    mul_pos (weylConst_pos (by positivity) _) (by positivity)
  have hl : 0 < A.size - A.loss (D / 12) :=
    pos_of_mul_pos_right (hs.trans_le hm) hw.le
  exact (div_lt_one A.size_pos).mpr (sub_pos.mp hl)

theorem R_pos (hq : 2 ≤ q) : 0 < R A q :=
  (sub_pos.mpr (x_lt_one A q)).trans_le (one_sub_x_le A hq)

theorem R_nonneg (hq : 2 ≤ q) : 0 ≤ R A q :=
  (R_pos A hq).le

theorem factor_pos (hq : 2 ≤ q) : 0 < factor A q := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have h : 0 < (q : ℝ) - 1 := by linarith
  have := dim_pos A q
  unfold factor
  positivity

variable (q)

theorem coeff_pos : 0 < coeff A q :=
  div_pos (weylConst_pos le_rfl _) (mul_pos (weylConst_pos le_rfl _) A.size_pos)

theorem M_nonneg (j : ℝ) : 0 ≤ M A q j :=
  mul_nonneg (coeff_pos A q).le (Finset.sum_nonneg fun _ hi =>
    Real.rpow_nonneg (A.leftOver_bounds hi).1.le _)

theorem coeff_cancel :
    coeff A q * weylConst ((q : ℝ) / 2) A.dim * A.size = 1 := by
  have hw := weylConst_pos (le_refl (0 : ℝ)) (A.dim + q)
  have hv := A.size_pos
  unfold coeff
  rw [div_mul_eq_mul_div, Domain.weyl_compose, Nat.add_comm q]
  field_simp

/-- Move the volume normalization into the resolvent deficit. -/
theorem coeff_loss (s : ℝ) :
    coeff A q * (weylConst ((q : ℝ) / 2) A.dim * (A.size - A.loss s)) =
      1 - A.fraction s := by
  have hv := A.size_pos
  unfold Domain.fraction
  rw [show A.size - A.loss s = A.size * (1 - A.loss s / A.size) by field_simp,
    ← mul_assoc, ← mul_assoc, coeff_cancel, one_mul]

variable {q}

theorem M_zero (hq : 2 ≤ q) : M A q 0 ≤ 1 - x A q := by
  have hm := A.residual_main hq (show (0 : ℝ) < 1 by norm_num)
  simp only [one_pow, mul_one, add_comm (q : ℝ) (A.dim : ℝ)] at hm
  unfold M x d
  rw [sub_zero, ← coeff_loss]
  exact mul_le_mul_of_nonneg_left hm (coeff_pos A q).le

theorem fraction_mono {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    A.fraction s ≤ A.fraction t :=
  div_le_div_of_nonneg_right (A.loss_mono hs hst) A.size_pos.le

/-- Cancellation of the chord moment with the shifted Weyl constant. -/
theorem chord_weyl (q : ℕ) (j : ℝ) (hj : j ≤ 1/2) :
    chord q j * weylConst ((q : ℝ) / 2 - j) A.dim =
    (Real.Gamma (2 - j) * (Real.Gamma (1 + d A q / 2) /
      Real.Gamma (1 + d A q / 2 - j))) * weylConst ((q : ℝ) / 2) A.dim := by
  have h1 := Real.Gamma_pos_of_pos (show 0 < 1 + (q : ℝ) / 2 - j by
    linarith [Nat.cast_nonneg (α := ℝ) q])
  have h2 := Real.Gamma_pos_of_pos (show 0 < 1 + d A q / 2 by have := dim_pos A q; positivity)
  unfold chord weylConst
  rw [show 1 + ((q : ℝ) / 2 - j) = 1 + (q : ℝ) / 2 - j by ring,
    show 1 + (q : ℝ) / 2 - j + (A.dim : ℝ) / 2 = 1 + d A q / 2 - j by unfold d; ring,
    show 1 + (q : ℝ) / 2 + (A.dim : ℝ) / 2 = 1 + d A q / 2 by unfold d; ring]
  generalize Real.Gamma (1 + (q : ℝ) / 2 - j) = u at h1 ⊢
  generalize Real.Gamma (1 + d A q / 2) = v at h2 ⊢
  field_simp

theorem chord_pos (q : ℕ) {j : ℝ} (hj : j ≤ 1/2) : 0 < chord q j := by
  have ht : 0 < 2 - j := by linarith
  have hu : 0 < 1 + (q : ℝ) / 2 - j := by linarith [Nat.cast_nonneg (α := ℝ) q]
  unfold chord
  positivity

/-- Apply the heat comparison at the shifted order p/2 and cancel both
q-dependent gamma factors before estimating the d-dependent ones. -/
theorem shifted_moment (hq : 2 ≤ q) {p : ℕ} (hp : 2 ≤ p) {j : ℝ}
    (hj : j ≤ 1/2) (hpj : (p : ℝ) / 2 = (q : ℝ) / 2 - j)
    (ht : 1 - A.fraction (((p : ℝ) + A.dim) / 12) ≤ R A q) :
    chord q j * (M A q j / R A q) ≤
      Real.Gamma (2 - j) * (Real.Gamma (1 + d A q / 2) /
        Real.Gamma (1 + d A q / 2 - j)) := by
  let g := Real.Gamma (2 - j) * (Real.Gamma (1 + d A q / 2) /
    Real.Gamma (1 + d A q / 2 - j))
  have hg : 0 ≤ g := by
    have h1 : 0 < 2 - j := by linarith
    have h2 : 0 < 1 + d A q / 2 - j := by linarith [dim_pos A q]
    have := dim_pos A q
    unfold g
    positivity
  have hm := A.residual_main hp (show (0 : ℝ) < 1 by norm_num)
  simp only [one_pow, mul_one, hpj] at hm
  rw [← mul_div_assoc]
  apply (div_le_iff₀ (R_pos A hq)).2
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hm (coeff_pos A q).le) (chord_pos q hj).le) ?_
  rw [mul_left_comm, ← mul_assoc (chord q j), chord_weyl A q j hj,
    mul_assoc g, mul_left_comm _ g, coeff_loss]
  exact mul_le_mul_of_nonneg_left ht hg

end Stacks.Moment
end
