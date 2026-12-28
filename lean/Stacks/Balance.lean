-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.Length
public import Stacks.Products
public import Stacks.Scaling

@[expose] public noncomputable section
namespace Stacks.Moment
open MeasureTheory Real Drum Stacks.Scalar

variable (A : Domain) {q : ℕ}

theorem a_pos (hq : 2 ≤ q) (hne : (A.active 1).Nonempty) : 0 < a A q := by
  have hm : 0 < M A q (1/2) := mul_pos (coeff_pos A q)
    (Finset.sum_pos (fun i hi => Real.rpow_pos_of_pos (A.leftOver_bounds hi).1 _) hne)
  exact mul_pos (mul_pos (factor_pos A hq) (by unfold mMinus; positivity))
    (mul_pos (chord_pos q le_rfl) (div_pos hm (R_pos A hq)))

/-- Integrating the joint value and gradient inequality with the concrete
chord and scale laws gives the factor 14.9. No positivity of F is needed. -/
theorem mu_bound (hq : 2 ≤ q) (Y : ℝ → ℝ) {F G : ℝ} (hf : 0 ≤ F) (hg : 0 ≤ G)
    (hy : ∀ l, 0 < l → 0 ≤ Y l)
    (hj : ∀ l, 0 < l → Y l ≤ (F + √(F^2 + 4*l^2*F*G))/2) :
    mu A q (chordLaw q) rho Y ≤ 14.9 * R A q * (F+G) := by
  have hr := R_pos A hq
  by_cases hne : (A.active 1).Nonempty
  · obtain ⟨hm, ha, hb⟩ := moments A hq
    have hp : ((if q = 2 then (610:ℝ) else 691) = 691 ∧
                (if q = 2 then (74:ℝ) else 52) = 52) ∨
              ((if q = 2 then (610:ℝ) else 691) = 610 ∧
                (if q = 2 then (74:ℝ) else 52) = 74) := by
      by_cases hq' : q = 2 <;> simp [hq']
    obtain ⟨D,E,hbound,hcost⟩ := majorant (a_pos A hq hne) hp ha hb hf hg
    have hm' := hm.trans (one_sub_x_le A hq)
    apply (mu_affine A hq Y (F/2) D E hy fun l hl => (hj l hl).trans (hbound l hl)).trans
    linarith only [mul_le_mul_of_nonneg_left hcost hr.le,
      mul_le_mul_of_nonneg_left hm' hf]
  · rw [mu, Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, mul_zero]
    positivity

/-- Section B4's averaged error at one positive residual energy. -/
def errorAt (q : ℕ) (Y : ℝ → ℝ) (t : ℝ) :=
  ∫ h, ∫ r, Y (ell A q t h r) ∂rho ∂chordLaw q

/-- The count identity converts the single-factor bound to the precise
finite mixture from Section B5. -/
theorem separated_error {B U : Domain} (hs : U.Separated B A) (Y : ℝ → ℝ)
    (hm : ∀ t : ℝ, 0 < t → -B.deficit (√t) ≤ errorAt A B.dim Y t) :
    1 - U.relative 1 ≤ M A B.dim 0 + mu A B.dim (chordLaw B.dim) rho Y / B.size := by
  have hdim : U.dim = A.dim + B.dim := by rw [hs.1.1, add_comm]
  have hvol := hs.2.1
  have hA := A.size_pos
  have hB := B.size_pos
  have h0 := weylConst_pos le_rfl B.dim
  have h1 := weylConst_pos le_rfl (A.dim + B.dim)
  have hw (i : ℕ) (hi : i ∈ A.active 1) :
      (dirichletCount B.carrier (A.leftOver 1 i) : ℝ) ≤
        (B.size + errorAt A B.dim Y (A.leftOver 1 i)) *
          (weylConst 0 B.dim * A.leftOver 1 i ^ ((B.dim:ℝ)/2)) := by
    have ht := (A.leftOver_bounds hi).1
    have he := hm _ ht
    rw [Domain.deficit, Real.sq_sqrt ht.le, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast ht.le,
      show (1:ℝ)/2 * B.dim = (B.dim:ℝ)/2 by ring] at he
    exact (div_le_iff₀ (mul_pos h0 (Real.rpow_pos_of_pos ht _))).mp (by linarith)
  have hcount := hs.2.2 1 zero_lt_one
  unfold Domain.relative Domain.deficit
  rw [one_pow, one_pow, mul_one, hcount, hdim, hvol]
  have heq : 1 - (B.size * A.size -
      (∑ i ∈ A.active 1, (dirichletCount B.carrier (A.leftOver 1 i) : ℝ)) /
        weylConst 0 (A.dim+B.dim)) / (B.size * A.size) =
      (∑ i ∈ A.active 1, (dirichletCount B.carrier (A.leftOver 1 i) : ℝ)) /
        (weylConst 0 (A.dim+B.dim) * A.size * B.size) := by
    field_simp
    ring
  rw [heq]
  apply (div_le_div_of_nonneg_right (Finset.sum_le_sum hw) (by positivity)).trans_eq
  unfold M mu coeff
  rw [sub_zero, Finset.sum_div, Finset.mul_sum, Finset.mul_sum, Finset.sum_div,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold errorAt
  field_simp

/-- Two analytic estimates required of the same scalar function. The
first is the mixture from Lemma B4.2. The second is Lemma B4.1. -/
def MatchedBounds (B : Domain) : Prop :=
  ∃ (Y : ℝ → ℝ) (F G : ℝ), 0 ≤ F ∧ 0 ≤ G ∧ F + G = B.loss (d A B.dim / 12) ∧
    (∀ l, 0 < l → 0 ≤ Y l) ∧
    (∀ l, 0 < l → Y l ≤ (F + √(F^2 + 4*l^2*F*G))/2) ∧
    ∀ t : ℝ, 0 < t → -B.deficit (√t) ≤ errorAt A B.dim Y t

/-- Proposition B5.1 at unit frequency, from the two resolvent estimates
and the product count identity. -/
theorem proposition_B5_1 {B U : Domain} (hs : U.Separated B A)
    (hq : 2 ≤ B.dim) (hm : MatchedBounds A B) : U.Comparison A B 1 := by
  obtain ⟨Y,F,G,hf,hg,he,hy,hj,hb⟩ := hm
  have hsum := separated_error A hs Y hb
  have hi := mu_bound A hq Y hf hg hy hj
  rw [he] at hi
  have ht : U.time 1 = d A B.dim / 12 := by
    rw [Domain.time, hs.1.1, Nat.cast_add, d]
    ring
  have hd : (U.dim:ℝ) = d A B.dim := by rw [hs.1.1, Nat.cast_add, d, add_comm]
  unfold Domain.Comparison Selection.Balance
  rw [ht, hd]
  change x A B.dim - 14.9 * R A B.dim * (B.loss (d A B.dim / 12) / B.size) ≤ _
  rw [← mul_div_assoc]
  linarith only [hsum, M_zero A hq, div_le_div_of_nonneg_right hi B.size_pos.le]

/-- Transport Proposition B5.1 to all frequencies. -/
theorem balance_all (sep : Domain.CountSeparation)
    (analytic : ∀ A B : Domain, 2 ≤ B.dim → MatchedBounds A B) :
    Domain.BalanceEstimate := by
  intro U A B hs hq k hk
  have he := Half.dilated_splits hs hk
  have hm := proposition_B5_1 (Half.dilated A hk) (Domain.separated sep (Regroup.splits_symm he))
    hq (analytic _ _ hq)
  have ht := (Half.dilated U hk).time_pos zero_lt_one
  have heq : (Half.dilated U hk).time 1 / k^2 = U.time k := by
    unfold Domain.time
    simp only [Half.dilated, one_pow, mul_one, div_div]
  unfold Domain.Comparison at *
  rw [Half.dilated_relative, Half.dilated_fraction _ hk ht,
    Half.dilated_fraction _ hk ht, heq] at hm
  exact hm

end Stacks.Moment
