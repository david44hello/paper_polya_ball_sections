-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.EvenCauchy

@[expose] public section

noncomputable section

namespace Stacks.Even

open MeasureTheory Set Filter Polynomial
open scoped Topology Real ContDiff

/-! ### Interior boundary values and an integrable majorant -/

def point (s ε : ℝ) : ℂ := (s : ℂ) + ε * Complex.I

@[simp] theorem point_re (s ε : ℝ) : (point s ε).re = s := by simp [point]
@[simp] theorem point_im (s ε : ℝ) : (point s ε).im = ε := by simp [point]

variable {R s ε : ℝ} {z : ℂ}

theorem point_denom_bound (R s ε : ℝ) :
    R ^ 2 - s ^ 2 ≤ ‖point s ε ^ 2 - (R : ℂ) ^ 2‖ := by
  have h := Complex.re_le_norm ((R : ℂ) ^ 2 - point s ε ^ 2)
  rw [norm_sub_rev] at h
  simp only [sq, Complex.sub_re, Complex.mul_re, point_re, point_im, Complex.ofReal_re,
    Complex.ofReal_im] at h ⊢
  nlinarith [sq_nonneg ε]

theorem transform_sq_div (hR : 0 < R) (hs : s ∈ Ioo (-R) R) (hε : 0 < ε) :
    transform R (point s ε) 1 ^ 2 = (π : ℂ) ^ 2 / (point s ε ^ 2 - (R : ℂ) ^ 2) := by
  have hpos : 0 < R ^ 2 - s ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hs.2) (sub_pos.mpr hs.1)]
  rw [eq_div_iff (norm_pos_iff.mp (hpos.trans_le (point_denom_bound R s ε))), mul_comm]
  exact transform_square hR (by simpa using hε)

theorem transform_bound (hR : 0 < R) (hs : s ∈ Ioo (-R) R) (hε : 0 < ε) :
    ‖transform R (point s ε) 1‖ ≤ π * arcsine R s := by
  have hpos : 0 < R ^ 2 - s ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hs.2) (sub_pos.mpr hs.1)]
  have ha := arcsine_pos hs
  apply (sq_le_sq₀ (norm_nonneg _) (mul_pos Real.pi_pos ha).le).mp
  rw [← norm_pow, transform_sq_div hR hs hε, norm_div, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos, arcsine, ← div_eq_mul_one_div, div_pow,
    Real.sq_sqrt hpos.le]
  exact div_le_div_of_nonneg_left (sq_nonneg _) hpos (point_denom_bound R s ε)

/-- For any square root, the absolute value of its real part is fixed by its square. -/
theorem abs_re_sqrt (u : ℂ) :
    |u.re| = Real.sqrt ((‖u ^ 2‖ + (u ^ 2).re) / 2) := by
  rw [← Real.sqrt_sq_eq_abs, norm_pow, Complex.sq_norm, Complex.normSq_apply,
    show (u ^ 2).re = u.re * u.re - u.im * u.im by rw [sq, Complex.mul_re]]
  congr 1
  ring

theorem transform_re_tendsto (hR : 0 < R) (hs : s ∈ Ioo (-R) R) :
    Tendsto (fun ε => (transform R (point s ε) 1).re) (𝓝[>] 0) (𝓝 0) := by
  have hpos : 0 < R ^ 2 - s ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hs.2) (sub_pos.mpr hs.1)]
  have hn : point s 0 ^ 2 - (R : ℂ) ^ 2 ≠ 0 :=
    norm_pos_iff.mp (hpos.trans_le (point_denom_bound _ _ _))
  let G (e : ℝ) := (π : ℂ) ^ 2 / (point s e ^ 2 - (R : ℂ) ^ 2)
  have hG : ContinuousAt G 0 := by
    unfold G
    exact continuousAt_const.div (by unfold point; fun_prop) hn
  have hlim : ContinuousAt (fun e => Real.sqrt ((‖G e‖ + (G e).re) / 2)) 0 := by
    fun_prop
  have h0 : Real.sqrt ((‖G 0‖ + (G 0).re) / 2) = 0 := by
    have hneg : π ^ 2 / (s ^ 2 - R ^ 2) < 0 :=
      div_neg_of_pos_of_neg (by positivity) (by linarith)
    have he : G 0 = ((π ^ 2 / (s ^ 2 - R ^ 2) : ℝ) : ℂ) := by simp [G, point]
    rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_neg hneg, Complex.ofReal_re]
    simp
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have ht := hlim.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  rw [h0] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with e he
  simp only [Function.comp_apply, abs_re_sqrt, transform_sq_div hR hs (show 0 < e from he), G]

/-- The Cauchy integral for the weighted monomial of degree j. -/
def weightedTransform (R : ℝ) (j : ℕ) (z : ℂ) : ℂ :=
  ∫ x in Ioo (-R) R, (x : ℂ) ^ j * kernel R z 1 x

theorem weighted_integrable (hR : 0 < R) (hz : 0 < z.im) (j : ℕ) :
    IntegrableOn (fun x : ℝ => (x : ℂ) ^ j * kernel R z 1 x) (Ioo (-R) R) :=
  (kernel_integrable hR hz 1).continuousOn_mul_of_subset (by fun_prop)
    isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self

theorem weighted_zero (R : ℝ) (z : ℂ) :
    weightedTransform R 0 z = transform R z 1 := by simp [weightedTransform, transform]

theorem weighted_succ (hR : 0 < R) (hz : 0 < z.im) (j : ℕ) :
    weightedTransform R (j + 1) z =
      z * weightedTransform R j z - (moment (-R) R (arcsine R) j : ℂ) := by
  unfold weightedTransform moment
  have hi : IntegrableOn (fun x : ℝ => ((x ^ j * arcsine R x : ℝ) : ℂ)) (Ioo (-R) R) :=
    (integrable_moment (arcsine_integrable hR) j).ofReal
  rw [← integral_const_mul, ← integral_complex_ofReal, ← integral_sub
    ((weighted_integrable hR hz j).const_mul z) hi]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x _
  dsimp only
  have hn := denominator_ne hz 1 x
  simp only [kernel, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_one, one_mul] at *
  field_simp
  ring

theorem eval_Q_succ (R s : ℝ) (j : ℕ) :
    (Q R (j + 1)).eval s =
      s * (Q R j).eval s - (1 / π) * moment (-R) R (arcsine R) j := by
  rw [eval_Q, eval_Q, Finset.sum_range_succ]
  simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
  have hsum : (∑ i ∈ Finset.range j, s ^ (j - i) * moment (-R) R (arcsine R) i) =
      s * ∑ i ∈ Finset.range j, s ^ (j - 1 - i) * moment (-R) R (arcsine R) i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [show j - i = j - 1 - i + 1 by have := Finset.mem_range.mp hi; omega, pow_succ']
    ring
  rw [hsum]
  ring

/-- A bound uniform in both the interior location and the regularisation parameter. -/
theorem weighted_bound (hR : 0 < R) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Ioo (-R) R, ∀ ε ∈ Ioc (0 : ℝ) 1,
      ‖weightedTransform R j (point s ε)‖ ≤ C * (1 + arcsine R s) := by
  induction j with
  | zero =>
    refine ⟨π, Real.pi_pos.le, fun s hs ε hε => ?_⟩
    rw [weighted_zero]
    exact (transform_bound hR hs hε.1).trans (by linarith [Real.pi_pos])
  | succ j ih =>
    obtain ⟨C, hC, h⟩ := ih
    let M := moment (-R) R (arcsine R) j
    refine ⟨(R + 1) * C + ‖M‖, by positivity, fun s hs ε hε => ?_⟩
    have hpt : ‖point s ε‖ ≤ R + 1 := by
      apply (norm_add_le _ _).trans
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hε.1]
      exact add_le_add (abs_lt.mpr hs).le hε.2
    rw [weighted_succ hR (show 0 < (point s ε).im by simpa using hε.1)]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, add_mul, mul_assoc]
    exact add_le_add (mul_le_mul hpt (h s hs ε hε) (norm_nonneg _) (by positivity))
      (le_mul_of_one_le_right (norm_nonneg M) (by linarith [arcsine_pos hs]))

theorem weighted_re_tendsto (hR : 0 < R) (hs : s ∈ Ioo (-R) R) (j : ℕ) :
    Tendsto (fun e => (weightedTransform R j (point s e)).re)
      (𝓝[>] 0) (𝓝 (π * (Q R j).eval s)) := by
  induction j with
  | zero => simpa [weighted_zero] using transform_re_tendsto hR hs
  | succ j ih =>
    obtain ⟨C, _, hC⟩ := weighted_bound hR j
    have him : Tendsto (fun e => e * (weightedTransform R j (point s e)).im)
        (𝓝[>] 0) (𝓝 0) := by
      apply Tendsto.zero_mul_isBoundedUnder_le
        (show Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds)
      refine ⟨C * (1 + arcsine R s), ?_⟩
      rw [eventually_map]
      filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with e he
      exact (Real.norm_eq_abs _).trans_le ((Complex.abs_im_le_norm _).trans (hC s hs e he))
    have he : π * (Q R (j + 1)).eval s =
        (s * (π * (Q R j).eval s) - 0) - moment (-R) R (arcsine R) j := by
      rw [eval_Q_succ]
      have := Real.pi_ne_zero
      field_simp
      ring
    rw [he]
    refine (((ih.const_mul s).sub him).sub_const _).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with e he'
    rw [weighted_succ hR (show 0 < (point s e).im by simpa using (show 0 < e from he')),
      Complex.sub_re, Complex.mul_re, point_re, point_im, Complex.ofReal_re]

end Stacks.Even
end
