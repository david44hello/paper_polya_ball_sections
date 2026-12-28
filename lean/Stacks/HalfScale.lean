-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.Half
public import Stacks.Stability

@[expose] public section
noncomputable section
open Drum
namespace Stacks.Half

variable {A B U : Domain} {k θ η : ℝ}

/-- Dilation by the target frequency, keeping the ambient dimension. -/
def dilated (A : Domain) (hk : 0 < k) : Domain :=
  ⟨A.dim, A.hd, dilateSet k A.carrier, dilate_open A.good hk⟩

theorem dilated_meanDeficit (A : Domain) (hk : 0 < k) {γ : ℝ} (hγ : 0 < γ) :
    (dilated A hk).meanDeficit γ 1 = k ^ A.dim * A.meanDeficit γ k := by
  simpa only [dilated, Domain.meanDeficit, Domain.size, freq, riesz, ite_eq_right hγ.ne']
    using dilate_freq A.good hk hγ

/-- The closed cutoff at energy t in the dilation corresponds exactly to
frequency k times the square root of t in the original domain. -/
theorem dilated_countGap (A : Domain) (hk : 0 < k) {t : ℝ} (ht : 0 < t) :
    countGap (dilated A hk).carrier t =
      weylConst 0 A.dim * (k ^ A.dim * t ^ ((A.dim : ℝ)/2)) *
        A.deficit (k * Real.sqrt t) := by
  have hw := weylConst_pos (le_refl (0 : ℝ)) A.dim
  have hpow : (k * Real.sqrt t) ^ A.dim = k ^ A.dim * t ^ ((A.dim : ℝ)/2) := by
    rw [mul_pow, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast ht.le]
    ring_nf
  simp only [dilated, countGap, Domain.deficit, Domain.size, vol_dilateSet hk,
    dirichletCount_dilateSet hk, hpow, mul_pow, Real.sq_sqrt ht.le]
  rw [mul_sub, mul_div_cancel₀ _ (by positivity)]
  ring

/-- Lemma B7.1 at arbitrary positive frequency, with the count bound
expressed in the volume units of the domain deficit. -/
theorem meanDeficit_half_scaled (A : Domain) (hd : 2 ≤ A.dim) (hk : 0 < k)
    (hθ : 0 ≤ θ) (hrange : θ ≤ 0.004 ∨ (θ ≤ 0.065 ∧ 15 ≤ (A.dim : ℝ)/2))
    (hgap : ∀ u : ℝ, 0 < u → u ≤ k →
      -θ * A.meanDeficit 1 k * k^2 / u^2 ≤ A.deficit u) :
    A.meanDeficit 1 k / 10 ≤ A.meanDeficit (1/2) k := by
  have h := meanDeficit_half (dilated A hk) hd hθ hrange (by
    intro t ht ht'
    have hu : 0 < k * Real.sqrt t := by positivity
    have huk : k * Real.sqrt t ≤ k :=
      mul_le_of_le_one_right hk.le (Real.sqrt_le_iff.mpr ⟨zero_le_one, by simpa using ht'⟩)
    rw [dilated_meanDeficit A hk zero_lt_one, dilated_countGap A hk ht]
    have hw := weylConst_pos (le_refl (0 : ℝ)) A.dim
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (hgap _ hu huk) (by positivity))
    change -θ * weylConst 0 A.dim * (k ^ A.dim * A.meanDeficit 1 k) *
      t ^ ((A.dim : ℝ)/2 - 1) = _
    rw [Real.rpow_sub_one ht.ne', mul_pow, Real.sq_sqrt ht.le]
    field_simp)
  rw [dilated_meanDeficit A hk zero_lt_one, dilated_meanDeficit A hk (by norm_num),
    mul_div_assoc] at h
  exact le_of_mul_le_mul_left h (pow_pos hk _)

/-- A sharp count in the first factor gives the mean deficit of the second
at order half the first dimension. Separation retains ties in that count. -/
theorem separated_mean (hs : U.Separated B A) (hk : 0 < k)
    (hcount : ∀ t : ℝ, 0 < t → (dirichletCount B.carrier t : ℝ) ≤
      weylConst 0 B.dim * B.size * t ^ ((B.dim : ℝ)/2)) :
    B.size * A.meanDeficit ((B.dim : ℝ)/2) k ≤ U.deficit k := by
  have hd : 0 < B.dim := B.hd
  have hγ : 0 < (B.dim : ℝ)/2 := by positivity
  have hw := weylConst_pos (le_refl (0 : ℝ)) B.dim
  have hr := A.sum_leftOver (E := k^2) hγ.le
  rw [riesz, ite_eq_right hγ.ne'] at hr
  have hsum : (dirichletCount U.carrier (k^2) : ℝ) ≤
      weylConst 0 B.dim * B.size * rieszMean ((B.dim : ℝ)/2) A.carrier (k^2) := by
    rw [hs.2.2 _ (sq_pos_of_pos hk)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hr (mul_nonneg hw.le B.size_pos.le))
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j hj => hcount _ (A.leftOver_bounds hj).1
  have he : (A.dim : ℝ) + 2 * ((B.dim : ℝ)/2) = ↑(B.dim + A.dim) := by
    push_cast
    ring
  unfold Domain.meanDeficit Domain.deficit
  rw [mul_sub, hs.2.1]
  apply sub_le_sub_left
  refine (div_le_div_of_nonneg_right hsum
    (mul_nonneg (weylConst_pos le_rfl U.dim).le (pow_pos hk _).le)).trans_eq ?_
  rw [he, Real.rpow_natCast, hs.1.1, ← Domain.weyl_compose]
  have hw' := weylConst_pos hγ.le A.dim
  field_simp

/-- Lemma B7.1 with separation and the closed interval count supplied.
The product time is no greater than the auxiliary time of order one. -/
theorem line_step (hd : 2 ≤ A.dim) (hs : U.Separated B A) (hB : B.dim = 1)
    (hk : 0 < k) (hθ : 0 ≤ θ)
    (hrange : θ ≤ 0.004 ∨ (θ ≤ 0.065 ∧ 15 ≤ (A.dim : ℝ)/2))
    (hgap : ∀ u : ℝ, 0 < u → u ≤ k →
      -θ * A.meanDeficit 1 k * k^2 / u^2 ≤ A.deficit u)
    (hcount : ∀ t : ℝ, 0 < t → (dirichletCount B.carrier t : ℝ) ≤
      weylConst 0 B.dim * B.size * t ^ ((B.dim : ℝ)/2)) :
    U.LineStep A k := by
  have hm := separated_mean hs hk hcount
  rw [hB, Nat.cast_one] at hm
  have ht : U.time k ≤ timeScale A.dim 1 k := by
    unfold Domain.time timeScale
    rw [hs.1.1, hB, Nat.cast_add, Nat.cast_one]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hl := (A.loss_mono (U.time_pos hk).le ht).trans (A.means hk le_rfl zero_lt_one).1
  have hh := (div_le_div_of_nonneg_right hl (by norm_num : (0 : ℝ) ≤ 10)).trans
    (meanDeficit_half_scaled A hd hk hθ hrange hgap)
  unfold Domain.LineStep Domain.relative
  rw [le_div_iff₀ U.size_pos, hs.2.1]
  refine le_of_eq_of_le ?_ ((mul_le_mul_of_nonneg_left hh B.size_pos.le).trans hm)
  have := A.size_pos
  field_simp

/-- The upper comparison at the order-one time of k controls the mean
at every smaller positive frequency u. -/
theorem mean_one_upper (A : Domain) (hk : 0 < k) {u : ℝ} (hu : 0 < u) (huk : u ≤ k) :
    A.meanDeficit 1 u ≤ 7 * A.meanDeficit 1 k * k^2 / u^2 := by
  have hr := timeScale_pos A.hd (σ := 1) zero_le_one hk
  have hm := (A.means hu le_rfl hr).2
  have hl := (A.means hk le_rfl hr).1
  have hscale : 6 * timeScale A.dim 1 u / timeScale A.dim 1 k = 6 * k^2 / u^2 := by
    unfold timeScale
    field_simp
  rw [hscale] at hm
  have hc : 1 + 6 * k^2 / u^2 ≤ 7 * k^2 / u^2 := by
    field_simp
    linarith only [pow_le_pow_left₀ hu.le huk 2]
  refine hm.trans ((mul_le_mul hc hl (A.loss_bounds hr.le).1 (by positivity)).trans_eq ?_)
  ring

/-- A uniform near bound implies the scaled count hypothesis with theta
equal to seven times eta. -/
theorem scaled_gap_of_near (hk : 0 < k) (hη : 0 ≤ η) (h : A.NearBound k η) :
    ∀ u : ℝ, 0 < u → u ≤ k →
      -(7 * η) * A.meanDeficit 1 k * k^2 / u^2 ≤ A.deficit u := by
  intro u hu huk
  refine le_trans ?_ (h u hu huk)
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonpos_left (mean_one_upper A hk hu huk)
    (neg_nonpos.mpr hη))
  ring

/-- The nonzero stability parameter gives theta equal to seven over two thousand. -/
theorem scaled_gap_one_div_2000 (hk : 0 < k) (h : A.NearBound k (1/2000)) :
    ∀ u : ℝ, 0 < u → u ≤ k →
      -(7/2000) * A.meanDeficit 1 k * k^2 / u^2 ≤ A.deficit u := by
  simpa only [mul_one_div] using scaled_gap_of_near hk (by norm_num) h

/-- The non-strict count case, in the same form for use with the line step. -/
theorem scaled_gap_zero (hk : 0 < k) (h : A.NearBound k 0) :
    ∀ u : ℝ, 0 < u → u ≤ k →
      -(0 : ℝ) * A.meanDeficit 1 k * k^2 / u^2 ≤ A.deficit u := by
  simpa only [mul_zero] using scaled_gap_of_near hk le_rfl h

/-- The line step for the full near-bound range, including the sharp
count case at zero. -/
theorem line_step_of_near (hd : 2 ≤ A.dim) (hs : U.Separated B A) (hB : B.dim = 1)
    (hk : 0 < k) (hη : 0 ≤ η) (hη' : η ≤ 1/2000) (h : A.NearBound k η)
    (hcount : ∀ t : ℝ, 0 < t → (dirichletCount B.carrier t : ℝ) ≤
      weylConst 0 B.dim * B.size * t ^ ((B.dim : ℝ)/2)) :
    U.LineStep A k :=
  line_step hd hs hB hk (θ := 7 * η) (by positivity) (.inl (by linarith))
    (scaled_gap_of_near hk hη h) hcount

end Stacks.Half
end
