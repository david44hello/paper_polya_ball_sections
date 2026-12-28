-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.StationaryMultiplier
public import Stacks.First

@[expose] public noncomputable section

open MeasureTheory Drum Set Filter Topology
namespace Stacks.Ball
open Stationary
variable {n : ℕ}

/-- Restricting the multiplier output to a measurable set can only decrease its squared norm. -/
theorem output_le {S : Set (Euc n)} (hS : MeasurableSet S) {a : ℝ} (ha : 0 ≤ a)
    (v : L2Euc n) : output S a v ≤ a ^ 2 * ‖v‖ ^ 2 := by
  let w := ballFourierMultiplier n a v
  have hw : ‖w‖ ≤ a * ‖v‖ :=
    ((ballFourierMultiplier n a).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (opNorm_ballFourierMultiplier_le ha) (norm_nonneg v))
  calc
    output S a v = ‖indicatorL2 S hS w‖ ^ 2 := (norm_sq_indicatorL2 S hS w).symm
    _ ≤ ‖w‖ ^ 2 := by
      rw [← norm_sq_indicatorL2_add_compl S hS w]
      exact le_add_of_nonneg_right (sq_nonneg _)
    _ ≤ (a * ‖v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg w) hw 2
    _ = a ^ 2 * ‖v‖ ^ 2 := mul_pow _ _ _

/-- For each fixed nonzero input, decreasing the coefficient below one
makes the form strictly negative for all sufficiently large cutoffs.
The kinetic term is fixed as the cutoff grows. Only measurability of S
is needed for the output bound. -/
theorem eventually_negative {S : Set (Euc n)} (hS : MeasurableSet S)
    {v : L2Euc n} (hne : v ≠ 0) {b : ℝ} (hb : b < 1) :
    ∀ᶠ a : ℝ in atTop, kinetic v - a ^ 2 * ‖v‖ ^ 2 + b * output S a v < 0 := by
  have hgap : 0 < 1 - max b 0 := sub_pos.mpr (max_lt hb zero_lt_one)
  have hgrow : Tendsto (fun a : ℝ => (1 - max b 0) * (a ^ 2 * ‖v‖ ^ 2)) atTop atTop :=
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).atTop_mul_const
      (pow_pos (norm_pos_iff.mpr hne) 2)).const_mul_atTop hgap
  filter_upwards [eventually_ge_atTop (0 : ℝ), hgrow.eventually_gt_atTop (kinetic v)] with a ha hk
  have ho : 0 ≤ output S a v := integral_nonneg fun _ => sq_nonneg _
  have hu : b * output S a v ≤ max b 0 * (a ^ 2 * ‖v‖ ^ 2) :=
    mul_le_mul (le_max_left _ _) (output_le hS ha v) ho (le_max_right _ _)
  linarith

open Drum.Axial in
/-- A smooth bump equal to one at the center and supported in the
closed ball of half the given radius yields a nonzero Dirichlet input. -/
theorem exists_supportedH1_ne_zero (c : Euc n) {r : ℝ} (hr : 0 < r) :
    ∃ v : L2Euc n, SupportedH1 (Metric.ball c r) v ∧ v ≠ 0 := by
  let f : ContDiffBump c :=
    ⟨(r / 2) / 2, r / 2, half_pos (half_pos hr), half_lt_self (half_pos hr)⟩
  have hf : (f : Euc n → ℝ) ∈ testFunctions (Metric.ball c r) := by
    refine ⟨f.contDiff, f.hasCompactSupport, ?_⟩
    rw [f.tsupport_eq]
    exact Metric.closedBall_subset_ball (half_lt_self hr)
  have hc := compact_of_mem hf
  refine ⟨inj f hc, Compression.supported_test Metric.isOpen_ball hf hc, ?_⟩
  have hm : 0 < mass (f : Euc n → ℝ) := by
    apply Drum.Projection.coreMassPos hf
    intro he
    have h1 : f c = 1 := f.one_of_mem_closedBall (Metric.mem_closedBall_self f.rIn_pos.le)
    exact one_ne_zero (h1.symm.trans (congrFun he c))
  have he : ‖(inj f hc : L2Euc n)‖ ^ 2 = mass (f : Euc n → ℝ) := inj_mass hc
  intro hz
  rw [hz, norm_zero] at he
  linarith

/-- The squared error in replacing the multiplier by multiplication by
the cutoff is bounded by the kinetic energy, uniformly in the cutoff. -/
theorem multiplier_error_sq_le {v : L2Euc n} (hv : Integrable (density v))
    {a : ℝ} (ha : 0 ≤ a) :
    ‖ballFourierMultiplier n a v - a • v‖ ^ 2 ≤ kinetic v := by
  have hsym (ξ : Euc n) : (hemisphereSymbol a ξ - a) ^ 2 ≤ ‖ξ‖ ^ 2 := by
    have hsq : a ^ 2 - ‖ξ‖ ^ 2 ≤ hemisphereSymbol a ξ ^ 2 := by
      rw [hemisphereSymbol_sq]
      exact le_max_left _ _
    nlinarith only [hsq, mul_nonneg (hemisphereSymbol_nonneg a ξ)
      (sub_nonneg.mpr (hemisphereSymbol_le ha ξ))]
  have hc : a • v = (a : ℂ) • v := (IsScalarTower.algebraMap_smul ℂ a v).symm
  rw [hc, ← (fourierL2 n).norm_map, map_sub, map_smul, norm_sq_L2Euc, kinetic]
  refine integral_mono_ae (integrable_norm_sq_L2Euc _) hv ?_
  filter_upwards [Lp.coeFn_sub (fourierL2 n (ballFourierMultiplier n a v))
    ((a : ℂ) • fourierL2 n v), fourier_ballFourierMultiplier a v,
    Lp.coeFn_smul (a : ℂ) (fourierL2 n v)] with η hsub hm hsmul
  rw [hsub, Pi.sub_apply, hm, hsmul, Pi.smul_apply, smul_eq_mul, ← sub_mul,
    norm_mul, mul_pow, density]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [rescaledHemisphere, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  exact hsym _

/-- Strong convergence of the normalized multiplier on the form domain.
For positive a the norm error is at most `√(kinetic v) / a`. -/
theorem tendsto_normalized_multiplier {v : L2Euc n} (hv : Integrable (density v)) :
    Tendsto (fun a : ℝ => a⁻¹ • ballFourierMultiplier n a v) atTop (𝓝 v) := by
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop tendsto_id :
    Tendsto (fun a : ℝ => Real.sqrt (kinetic v) / a) atTop (𝓝 0))
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
  have he := Real.le_sqrt_of_sq_le (multiplier_error_sq_le hv ha.le)
  calc
    ‖a⁻¹ • ballFourierMultiplier n a v - v‖ =
        ‖a⁻¹ • (ballFourierMultiplier n a v - a • v)‖ := by
      rw [smul_sub, inv_smul_smul₀ ha.ne']
    _ ≤ Real.sqrt (kinetic v) / a := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le), div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left he (inv_nonneg.mpr ha.le)

end Stacks.Ball

namespace Stacks.Paper
open Stationary Ball
variable {n : ℕ}

/-- Theorem 1.3 and its sharpness for each fixed admissible nonzero input. -/
theorem ball_estimate_sharp (hn : 1 ≤ n) (c : Euc n) {r : ℝ} (hr : 0 < r)
    {v : L2Euc n} (hv : SupportedH1 (Metric.ball c r) v) (hne : v ≠ 0) :
    (∀ a : ℝ, 0 ≤ a → 0 < form (Metric.ball c r) a v) ∧
    ∀ b : ℝ, b < 1 → ∀ᶠ a : ℝ in atTop,
      kinetic v - a ^ 2 * ‖v‖ ^ 2 + b * output (Metric.ball c r) a v < 0 :=
  ⟨fun a ha => ball_estimate hn c r a hr ha v hv hne,
    fun _ hb => eventually_negative Metric.isOpen_ball.measurableSet hne hb⟩

/-- On every open ball of positive radius the strict estimate holds
uniformly in the cutoff and the nonzero input exactly for coefficients
at least one. The necessity uses a single smooth bump in that ball. -/
theorem ball_coefficient_iff (hn : 1 ≤ n) (c : Euc n) {r : ℝ} (hr : 0 < r) (b : ℝ) :
    (∀ a : ℝ, 0 ≤ a → ∀ v : L2Euc n, SupportedH1 (Metric.ball c r) v → v ≠ 0 →
      0 < kinetic v - a ^ 2 * ‖v‖ ^ 2 + b * output (Metric.ball c r) a v) ↔ 1 ≤ b := by
  constructor
  · intro h
    by_contra! hb
    obtain ⟨v, hv, hne⟩ := exists_supportedH1_ne_zero c hr
    have hneg := (ball_estimate_sharp hn c hr hv hne).2 b hb
    obtain ⟨a, ha, hlt⟩ := ((eventually_ge_atTop (0 : ℝ)).and hneg).exists
    exact (h a ha v hv hne).asymm hlt
  · intro hb a ha v hv hne
    have ho : 0 ≤ output (Metric.ball c r) a v := integral_nonneg fun _ => sq_nonneg _
    exact (ball_estimate hn c r a hr ha v hv hne).trans_le
      (add_le_add_right (le_mul_of_one_le_left ho hb) _)

end Stacks.Paper
