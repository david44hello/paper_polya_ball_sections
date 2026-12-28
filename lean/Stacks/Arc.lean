-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core

@[expose] public section

noncomputable section

namespace Stacks.Arc

open Drum
open MeasureTheory Set Filter Polynomial
open scoped Topology

/-! ## The finite Hilbert transform of the arcsine density

The normalization is `Hf(s) = (1/π) pv ∫ f(x)/(s-x) dx`.
We evaluate the symmetric principal value at every interior point of
the interval. An explicit logarithmic primitive gives the constant
case, and polynomial division gives all higher moments.
-/

/-- Height of the upper semicircle of radius `R`. -/
def semicircle (R x : ℝ) : ℝ :=
  Real.sqrt (R ^ 2 - x ^ 2)

/-- The unnormalized arcsine density on `(-R,R)`, extended by zero.
The endpoint values are zero under the convention `0⁻¹ = 0`. -/
def weight (R x : ℝ) : ℝ :=
  (semicircle R x)⁻¹

/-- The `j`-th unnormalized moment of the arcsine density. -/
def moment (R : ℝ) (j : ℕ) : ℝ :=
  ∫ x in -R..R, x ^ j * weight R x

/-- The polynomial correction in the arcsine Cauchy transform.
Polynomial division gives `Q₀ = 0` and `Q_{j+1} = X Q_j - μ_j/π`,
where `μ_j` is the unnormalized arcsine moment. -/
def Q (R : ℝ) : ℕ → ℝ[X]
  | 0 => 0
  | j + 1 => X * Q R j - C (moment R j / Real.pi)

/-- The Cauchy kernel multiplied by the arcsine density.
The factor `1/π` is inserted after integration. -/
def kernel (R s x : ℝ) : ℝ :=
  1 / (s - x) * weight R x

/-- The integral with a symmetric interval of radius `ε` removed
around `s`. For `0 < ε < min (s + R) (R - s)` both intervals
are positively oriented and avoid the pole. -/
def truncatedIntegral (R s ε : ℝ) (f : ℝ → ℝ) : ℝ :=
  (∫ x in -R..s - ε, f x) + (∫ x in s + ε..R, f x)

variable {R s x a b : ℝ}

private theorem radius_pos (hs : s ∈ Ioo (-R) R) : 0 < R := by
  linarith [hs.1, hs.2]

private theorem radicand_pos (hx : x ∈ Ioo (-R) R) :
    0 < R ^ 2 - x ^ 2 := by
  nlinarith only [mul_pos (sub_pos.mpr hx.2)
    (show 0 < R + x by linarith [hx.1])]

theorem semicircle_pos (hx : x ∈ Ioo (-R) R) :
    0 < semicircle R x :=
  Real.sqrt_pos.2 (radicand_pos hx)

theorem semicircle_sq (hx : x ∈ Ioo (-R) R) :
    semicircle R x ^ 2 = R ^ 2 - x ^ 2 :=
  Real.sq_sqrt (radicand_pos hx).le

theorem continuous_semicircle (R : ℝ) : Continuous (semicircle R) := by
  unfold semicircle
  fun_prop

private theorem semicircle_deriv (hx : x ∈ Ioo (-R) R) :
    HasDerivAt (semicircle R) (-x / semicircle R x) x := by
  have hp := radicand_pos hx
  have hu : 0 < Real.sqrt (R ^ 2 - x ^ 2) := Real.sqrt_pos.2 hp
  refine (((hasDerivAt_pow 2 x).const_sub (R ^ 2)).sqrt hp.ne').congr_deriv ?_
  unfold semicircle
  norm_num
  field_simp

/-! ### Integrability and total mass -/

/-- A continuous primitive of the arcsine density on the closed interval,
written using the tangent half-angle formula. -/
private def angle (R x : ℝ) : ℝ :=
  2 * Real.arctan (x / (R + semicircle R x))

private theorem continuous_angle (hR : 0 < R) :
    Continuous (angle R) := by
  have hd (x : ℝ) : R + semicircle R x ≠ 0 :=
    (add_pos_of_pos_of_nonneg hR (Real.sqrt_nonneg _)).ne'
  have h : Continuous (fun x : ℝ => x / (R + semicircle R x)) :=
    continuous_id.div (continuous_const.add (continuous_semicircle R)) hd
  exact continuous_const.mul (Real.continuous_arctan.comp h)

private theorem angle_deriv (hR : 0 < R) (hx : x ∈ Ioo (-R) R) :
    HasDerivAt (angle R) (weight R x) x := by
  have hu := semicircle_pos hx
  have hd := add_pos hR hu
  have hg : HasDerivAt (fun t : ℝ => t / (R + semicircle R t))
      ((1 + (x / (R + semicircle R x)) ^ 2) / (2 * semicircle R x)) x := by
    refine ((hasDerivAt_id' x).div
      ((semicircle_deriv hx).const_add R) hd.ne').congr_deriv ?_
    field_simp
    nlinarith only [semicircle_sq hx]
  have ha : 0 < 1 + (x / (R + semicircle R x)) ^ 2 := by positivity
  refine (((Real.hasDerivAt_arctan (x / (R + semicircle R x))).comp x hg).const_mul
    2).congr_deriv ?_
  unfold weight
  field_simp

/-- For every positive radius the inverse semicircle is integrable,
including at the two singular endpoints. -/
theorem weight_integrable (hR : 0 < R) :
    IntervalIntegrable (weight R) volume (-R) R := by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le
    (show -R ≤ R by linarith)).2
  exact intervalIntegral.integrableOn_deriv_of_nonneg
    (continuous_angle hR).continuousOn
    (fun _ hx => angle_deriv hR hx)
    (fun _ _ => inv_nonneg.mpr (Real.sqrt_nonneg _))

/-- The total mass of the unnormalized arcsine density is `π`,
independently of the positive radius. -/
theorem moment_zero (hR : 0 < R) : moment R 0 = Real.pi := by
  simp only [moment, pow_zero, one_mul]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (show -R ≤ R by linarith) (continuous_angle hR).continuousOn
    (fun _ hx => angle_deriv hR hx) (weight_integrable hR)]
  simp only [angle, semicircle, neg_sq, sub_self, Real.sqrt_zero, add_zero,
    neg_div, div_self hR.ne', Real.arctan_neg, Real.arctan_one]
  ring

private theorem weighted_integrable (hR : 0 < R)
    (ha : -R ≤ a) (hab : a ≤ b) (hb : b ≤ R)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc a b)) :
    IntervalIntegrable (fun x => g x * weight R x) volume a b := by
  have hw := (intervalIntegrable_iff_integrableOn_Ioo_of_le
    (show -R ≤ R by linarith)).1 (weight_integrable hR)
  apply (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).2
  exact (hw.mono_set (Ioo_subset_Ioo ha hb)).continuousOn_mul_of_subset
    hg isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self

/-- Every polynomial moment of the arcsine density is absolutely
integrable on the interval of positive radius. -/
theorem moment_integrable (hR : 0 < R) (j : ℕ) :
    IntervalIntegrable (fun x => x ^ j * weight R x) volume (-R) R :=
  weighted_integrable hR le_rfl (by linarith) le_rfl
    (continuousOn_id.pow j)

/-! ### The correction polynomials -/

/-- The explicit finite moment formula for the polynomial `Q_j`
of Section 3, valid also for the empty sum at `j = 0`. -/
theorem eval_Q (R s : ℝ) (j : ℕ) :
    (Q R j).eval s =
      -(∑ i ∈ Finset.range j, s ^ (j - 1 - i) * moment R i) / Real.pi := by
  induction j with
  | zero => simp [Q]
  | succ j ih =>
    have hstep :
        (∑ i ∈ Finset.range j, s ^ (j - i) * moment R i) =
          s * ∑ i ∈ Finset.range j, s ^ (j - 1 - i) * moment R i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i hi
      have hij := Finset.mem_range.mp hi
      rw [show j - i = j - 1 - i + 1 by omega, pow_succ', mul_assoc]
    rw [Q, eval_sub, eval_mul, eval_X, eval_C, ih, Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.sub_self,
      pow_zero, one_mul, hstep]
    ring

/-- No power of degree at least `j` occurs in `Q_j`. -/
theorem coeff_Q_of_le (R : ℝ) (j k : ℕ) (hjk : j ≤ k) :
    (Q R j).coeff k = 0 := by
  induction j generalizing k with
  | zero => simp [Q]
  | succ j ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [Q, coeff_sub, coeff_X_mul]
      simpa [coeff_C] using ih k (by omega)

/-- For positive radius the coefficient of `X^j` in `Q_{j+1}` is
exactly `-1`. Together with `coeff_Q_of_le` this gives its leading term. -/
theorem coeff_Q_succ (hR : 0 < R) (j : ℕ) :
    (Q R (j + 1)).coeff j = -1 := by
  induction j with
  | zero =>
    simp [Q, moment_zero hR]
  | succ j ih =>
    rw [Q, coeff_sub, coeff_X_mul]
    simpa [coeff_C] using ih

/-! ### Symmetric truncation of the ordinary moments -/

private theorem cut_limits (s : ℝ) :
    Tendsto (fun ε : ℝ => s - ε) (𝓝[>] 0) (𝓝 s) ∧
    Tendsto (fun ε : ℝ => s + ε) (𝓝[>] 0) (𝓝 s) := by
  have h : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  constructor
  · simpa only [sub_zero] using h.const_sub s
  · simpa only [add_zero] using h.const_add s

private theorem eventually_cuts (hs : s ∈ Ioo (-R) R) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      -R ≤ s - ε ∧ s - ε ≤ R ∧ -R ≤ s + ε ∧ s + ε ≤ R ∧
      (∀ x ∈ Icc (-R) (s - ε), s - x ≠ 0) ∧
      (∀ x ∈ Icc (s + ε) R, s - x ≠ 0) := by
  have hl : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < s + R :=
    mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (show 0 < s + R by linarith [hs.1]))
  have hr : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < R - s :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (sub_pos.mpr hs.2))
  filter_upwards [self_mem_nhdsWithin, hl, hr] with ε (hε : 0 < ε) h₁ h₂
  refine ⟨by linarith, by linarith [hs.2], by linarith [hs.1],
    by linarith, ?_, ?_⟩
  · intro x hx
    exact ne_of_gt (by linarith [hx.2])
  · intro x hx
    exact ne_of_lt (by linarith [hx.1])

/-- Removing a shrinking symmetric interval around an interior point
does not change the limiting value of an ordinary arcsine moment. -/
theorem tendsto_truncated_moment (hs : s ∈ Ioo (-R) R) (j : ℕ) :
    Tendsto
      (fun ε => truncatedIntegral R s ε (fun x => x ^ j * weight R x))
      (𝓝[>] 0) (𝓝 (moment R j)) := by
  have hR := radius_pos hs
  let f : ℝ → ℝ := fun x => x ^ j * weight R x
  have hc : ContinuousOn f (Ioo (-R) R) := by
    intro x hx
    exact ((continuousAt_id.pow j).mul
      ((continuous_semicircle R).continuousAt.inv₀
        (semicircle_pos hx).ne')).continuousWithinAt
  have hl : IntervalIntegrable f volume (-R) s :=
    weighted_integrable hR le_rfl hs.1.le hs.2.le (continuousOn_id.pow j)
  have hr : IntervalIntegrable f volume s R :=
    weighted_integrable hR hs.1.le hs.2.le le_rfl (continuousOn_id.pow j)
  have hp (a : ℝ) (hi : IntervalIntegrable f volume a s) :
      ContinuousAt (fun t => ∫ x in a..t, f x) s :=
    (intervalIntegral.integral_hasDerivAt_right hi
      (hc.stronglyMeasurableAtFilter isOpen_Ioo s hs)
      (hc.continuousAt (isOpen_Ioo.mem_nhds hs))).continuousAt
  have hright : ContinuousAt (fun t => ∫ x in t..R, f x) s := by
    have he : (fun t => ∫ x in t..R, f x) =
        fun t => -(∫ x in R..t, f x) := by
      funext t
      rw [intervalIntegral.integral_symm]
    rw [he]
    exact (hp R hr.symm).neg
  change Tendsto (fun ε => truncatedIntegral R s ε f)
    (𝓝[>] 0) (𝓝 (∫ x in -R..R, f x))
  rw [← intervalIntegral.integral_add_adjacent_intervals hl hr]
  exact ((hp (-R) hl).tendsto.comp (cut_limits s).1).add
    (hright.tendsto.comp (cut_limits s).2)

/-! ### A logarithmic primitive for the constant Cauchy transform -/

/-- The positive numerator in the logarithmic primitive. -/
private def logArg (R s x : ℝ) : ℝ :=
  R ^ 2 - s * x + semicircle R s * semicircle R x

private theorem continuous_logArg (R s : ℝ) :
    Continuous (logArg R s) := by
  unfold logArg semicircle
  fun_prop

private theorem logArg_pos (hs : s ∈ Ioo (-R) R) (hx : x ∈ Icc (-R) R) :
    0 < logArg R s x := by
  have hx₂ : 0 ≤ R ^ 2 - x ^ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hx.2)
      (show 0 ≤ R + x by linarith [hx.1])]
  have hp : 0 < R ^ 2 - s * x := by
    nlinarith only [radicand_pos hs, hx₂, sq_nonneg (s - x)]
  exact add_pos_of_pos_of_nonneg hp
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- An antiderivative of `A(x)/(s-x)` on either side of the pole.
The real logarithm satisfies `log (-u) = log u`, so one formula
works on both components of the punctured interval. -/
private def primitive (R s x : ℝ) : ℝ :=
  (Real.log (logArg R s x) - Real.log (R * (s - x))) / semicircle R s

private theorem primitive_deriv (hs : s ∈ Ioo (-R) R)
    (hx : x ∈ Ioo (-R) R) (hne : s - x ≠ 0) :
    HasDerivAt (primitive R s) (kernel R s x) x := by
  have hR := radius_pos hs
  have hu := semicircle_pos hx
  have hv := semicircle_pos hs
  have hn := logArg_pos hs (Ioo_subset_Icc_self hx)
  have hd : HasDerivAt (logArg R s)
      (-s + semicircle R s * (-x / semicircle R x)) x := by
    refine ((((hasDerivAt_id' x).const_mul s).const_sub (R ^ 2)).add
      ((semicircle_deriv hx).const_mul (semicircle R s))).congr_deriv ?_
    simp
  have he : HasDerivAt (fun t : ℝ => Real.log (R * (s - t)))
      (-1 / (s - x)) x := by
    refine ((((hasDerivAt_id' x).const_sub s).const_mul R).log
      (mul_ne_zero hR.ne' hne)).congr_deriv ?_
    field_simp
  refine (((hd.log hn.ne').sub he).div_const (semicircle R s)).congr_deriv ?_
  unfold kernel weight
  field_simp
  unfold logArg
  linear_combination semicircle R s * (semicircle_sq hx) -
    semicircle R x * (semicircle_sq hs)

private theorem primitive_endpoints (R s : ℝ) :
    primitive R s (-R) = primitive R s R := by
  have hl : logArg R s (-R) = R * (s - -R) := by
    simp only [logArg, semicircle, neg_sq, sub_self, Real.sqrt_zero,
      mul_zero, add_zero]
    ring
  have hr : logArg R s R = -(R * (s - R)) := by
    simp only [logArg, semicircle, sub_self, Real.sqrt_zero, mul_zero, add_zero]
    ring
  unfold primitive
  rw [hl, hr, Real.log_neg_eq_log]
  simp

private theorem integral_kernel (hs : s ∈ Ioo (-R) R)
    (ha : -R ≤ a) (hab : a ≤ b) (hb : b ≤ R)
    (hgap : ∀ x ∈ Icc a b, s - x ≠ 0) :
    (∫ x in a..b, kernel R s x) = primitive R s b - primitive R s a := by
  have hR := radius_pos hs
  have hi : IntervalIntegrable (kernel R s) volume a b :=
    weighted_integrable hR ha hab hb
      (g := fun x => 1 / (s - x))
      (continuousOn_const.div (continuousOn_const.sub continuousOn_id) hgap)
  have hc : ContinuousOn (primitive R s) (Icc a b) := by
    intro x hx
    have hn := logArg_pos hs (Icc_subset_Icc ha hb hx)
    have he : Continuous (fun t : ℝ => R * (s - t)) := by fun_prop
    exact ((((continuous_logArg R s).continuousAt.log hn.ne').sub
      (he.continuousAt.log (mul_ne_zero hR.ne' (hgap x hx)))).div_const
        (semicircle R s)).continuousWithinAt
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hc
    (fun x hx => primitive_deriv hs (Ioo_subset_Ioo ha hb hx)
      (hgap x (Ioo_subset_Icc_self hx))) hi

/-- The symmetric principal value of the Cauchy transform of the
arcsine density is zero at every point strictly between the endpoints.
The logarithmic singularities at `s-ε` and `s+ε` cancel exactly. -/
theorem tendsto_truncated_kernel (hs : s ∈ Ioo (-R) R) :
    Tendsto (fun ε => truncatedIntegral R s ε (kernel R s))
      (𝓝[>] 0) (𝓝 0) := by
  have hc : ContinuousAt (fun x => Real.log (logArg R s x)) s :=
    (continuous_logArg R s).continuousAt.log
      (logArg_pos hs (Ioo_subset_Icc_self hs)).ne'
  have ht : Tendsto
      (fun ε : ℝ =>
        (Real.log (logArg R s (s - ε)) - Real.log (logArg R s (s + ε))) /
          semicircle R s)
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def, sub_self, zero_div] using
      ((hc.tendsto.comp (cut_limits s).1).sub
        (hc.tendsto.comp (cut_limits s).2)).div_const (semicircle R s)
  refine ht.congr' ?_
  filter_upwards [eventually_cuts hs] with ε hε
  obtain ⟨ha, hb, hc', hd, hl, hr⟩ := hε
  unfold truncatedIntegral
  rw [integral_kernel hs le_rfl ha hb hl,
    integral_kernel hs hc' hd le_rfl hr, primitive_endpoints R s]
  have he : R * (s - (s + ε)) = -(R * (s - (s - ε))) := by ring
  unfold primitive
  rw [he, Real.log_neg_eq_log]
  ring

/-! ### Polynomial division and the principal value recurrence -/

private theorem kernel_monomial_integrable (hR : 0 < R)
    (ha : -R ≤ a) (hab : a ≤ b) (hb : b ≤ R)
    (hgap : ∀ x ∈ Icc a b, s - x ≠ 0) (j : ℕ) :
    IntervalIntegrable (fun x => x ^ j * kernel R s x) volume a b := by
  have hg : ContinuousOn (fun x => x ^ j * (1 / (s - x))) (Icc a b) :=
    (continuousOn_id.pow j).mul
      (continuousOn_const.div (continuousOn_const.sub continuousOn_id) hgap)
  simpa only [kernel, mul_assoc] using weighted_integrable hR ha hab hb hg

/-- On a closed subinterval avoiding the pole, division of `x^(j+1)`
by `s-x` converts the Cauchy integral into the preceding Cauchy
integral multiplied by `s`, minus the ordinary weighted moment.
The subinterval may include either endpoint of the semicircle. -/
theorem integral_kernel_succ (hR : 0 < R)
    (ha : -R ≤ a) (hab : a ≤ b) (hb : b ≤ R)
    (hgap : ∀ x ∈ Icc a b, s - x ≠ 0) (j : ℕ) :
    (∫ x in a..b, x ^ (j + 1) * kernel R s x) =
      s * (∫ x in a..b, x ^ j * kernel R s x) -
        ∫ x in a..b, x ^ j * weight R x := by
  have hk := kernel_monomial_integrable hR ha hab hb hgap j
  have hm : IntervalIntegrable (fun x => x ^ j * weight R x) volume a b :=
    weighted_integrable hR ha hab hb (continuousOn_id.pow j)
  rw [← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (hk.const_mul s) hm]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le hab] at hx
  have hne := hgap x hx
  dsimp only
  rw [pow_succ]
  unfold kernel
  field_simp
  ring

/-- The exact moment recurrence for symmetric truncations at an
interior point, valid for every sufficiently small positive cutoff. -/
theorem truncated_kernel_succ (hs : s ∈ Ioo (-R) R) (j : ℕ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      truncatedIntegral R s ε (fun x => x ^ (j + 1) * kernel R s x) =
        s * truncatedIntegral R s ε (fun x => x ^ j * kernel R s x) -
          truncatedIntegral R s ε (fun x => x ^ j * weight R x) := by
  have hR := radius_pos hs
  filter_upwards [eventually_cuts hs] with ε hε
  obtain ⟨ha, hb, hc, hd, hl, hr⟩ := hε
  unfold truncatedIntegral
  rw [integral_kernel_succ hR le_rfl ha hb hl j,
    integral_kernel_succ hR hc hd le_rfl hr j]
  ring

/-- The arcsine monomial Hilbert transform identity of Section 3.

For every natural number `j` and every `-R < s < R`, the symmetric
principal value of
`(1/π) ∫ x^j / ((s-x) √(R²-x²)) dx` over `(-R,R)` exists and equals
`Q_j(s)`. The polynomial is given explicitly by `eval_Q`.
No principal value or moment hypotheses are required. -/
theorem hilbert_monomial (hs : s ∈ Ioo (-R) R) (j : ℕ) :
    Tendsto
      (fun ε =>
        truncatedIntegral R s ε (fun x => x ^ j * kernel R s x) / Real.pi)
      (𝓝[>] 0) (𝓝 ((Q R j).eval s)) := by
  induction j with
  | zero =>
    simpa only [Q, eval_zero, pow_zero, one_mul, zero_div] using
      (tendsto_truncated_kernel hs).div_const Real.pi
  | succ j ih =>
    rw [Q, eval_sub, eval_mul, eval_X, eval_C]
    refine ((ih.const_mul s).sub
      ((tendsto_truncated_moment hs j).div_const Real.pi)).congr' ?_
    filter_upwards [truncated_kernel_succ hs j] with ε hε
    rw [hε]
    ring

private theorem integral_eval_kernel (hR : 0 < R)
    (ha : -R ≤ a) (hab : a ≤ b) (hb : b ≤ R)
    (hgap : ∀ x ∈ Icc a b, s - x ≠ 0) (p : ℝ[X]) :
    (∫ x in a..b, p.eval x * kernel R s x) =
      ∑ j ∈ Finset.range (p.natDegree + 1),
        p.coeff j * (∫ x in a..b, x ^ j * kernel R s x) := by
  have hi (j : ℕ) := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1
    (kernel_monomial_integrable hR ha hab hb hgap j)
  simp only [intervalIntegral.integral_of_le hab, eval_eq_sum_range,
    Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ (fun j _ => (hi j).const_mul (p.coeff j))]
  simp only [integral_const_mul]

/-- The finite Hilbert transform of any real polynomial multiplied
by the arcsine density is polynomial throughout the open interval.
Its value at `s` is the coefficient-weighted sum of the correction
polynomials `Q_j(s)`. The sole geometric assumption is `-R < s < R`. -/
theorem hilbert_polynomial (hs : s ∈ Ioo (-R) R) (p : ℝ[X]) :
    Tendsto
      (fun ε =>
        truncatedIntegral R s ε (fun x => p.eval x * kernel R s x) / Real.pi)
      (𝓝[>] 0)
      (𝓝 (∑ j ∈ Finset.range (p.natDegree + 1),
        p.coeff j * (Q R j).eval s)) := by
  have hR := radius_pos hs
  have ht : Tendsto
      (fun ε => ∑ j ∈ Finset.range (p.natDegree + 1),
        p.coeff j *
          (truncatedIntegral R s ε (fun x => x ^ j * kernel R s x) / Real.pi))
      (𝓝[>] 0)
      (𝓝 (∑ j ∈ Finset.range (p.natDegree + 1),
        p.coeff j * (Q R j).eval s)) :=
    tendsto_finsetSum _ fun j _ => (hilbert_monomial hs j).const_mul (p.coeff j)
  refine ht.congr' ?_
  filter_upwards [eventually_cuts hs] with ε hε
  obtain ⟨ha, hb, hc, hd, hl, hr⟩ := hε
  unfold truncatedIntegral
  rw [integral_eval_kernel hR le_rfl ha hb hl p,
    integral_eval_kernel hR hc hd le_rfl hr p]
  simp only [div_eq_mul_inv, add_mul, mul_add, Finset.sum_add_distrib,
    Finset.sum_mul, mul_assoc]

end Stacks.Arc

end
