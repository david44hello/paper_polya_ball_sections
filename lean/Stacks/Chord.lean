-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Drum.Proofs.ChordAverage
public import Stacks.MomentLawScalar

@[expose] public section
noncomputable section

open MeasureTheory Real

namespace Stacks.Chord

open Drum Stacks.Moment

variable {n : ℕ}

/-- The square root on the transverse unit ball, extended by zero. -/
def f (p : Euc n) : ℝ := √(1 - ‖p‖ ^ 2)

def J (n : ℕ) : ℝ := ∫ p : Euc n, f p

def kernel (z p : Euc n) : ℝ := (f (p + z) - f p) ^ 2 / √|1 - ‖p‖ ^ 2|

def Iminus (z : Euc n) : ℝ := ∫ p in {p : Euc n | ‖p‖ < 1}, kernel z p

def Iplus (z : Euc n) : ℝ := ∫ p in {p : Euc n | 1 < ‖p‖}, kernel z p

def Izero (z : Euc n) : ℝ := ∫ p in {p : Euc n | 1 < ‖p + z‖}, f p

/-- The three contributions to the transverse Fourier weight. -/
def W (z : Euc n) : ℝ :=
  5 / 2 * Iminus z - 3 / 2 * Izero z + 5 * π / (3 * √2) * Iplus z

open Drum.ChordAverage

/-- The term with the translated exterior as an integral over the whole space. -/
def zeroKernel (z : Euc n) : Euc n → ℝ := {p | 1 < ‖p + z‖}.indicator f

theorem Izero_eq (z : Euc n) : Izero z = ∫ p, zeroKernel z p := by
  rw [Izero, zeroKernel, integral_indicator (measurableSet_lt measurable_const (by fun_prop))]

/-- The translated exterior restricts to the translated exterior of the
unit interval after rescaling a nondegenerate chord. -/
theorem zeroKernel_scaled (x : ℝ) {y : Euc n} (hy : y ∈ base n) (u : ℝ) :
    zeroKernel (EuclideanSpace.single 0 x) (join (h y * u, y)) =
      h y * {p : ℝ | 1 < |p + x / h y|}.indicator Scalar.f u := by
  have hp := hpos hy
  have hm : f (join (h y * u, y)) = h y * Scalar.f u := by
    simpa only [fiber, ChordAverage.kernel, value, Real.norm_eq_abs, sq_abs, f, Scalar.f]
      using scaled .mass x hy u
  have he (v : ℝ) : 1 - ((h y * v) ^ 2 + ‖y‖ ^ 2) = h y ^ 2 * (1 - v ^ 2) := by
    rw [mul_pow, hsq hy]
    ring
  have ht : 1 < ‖join (h y * u, y) + EuclideanSpace.single 0 x‖ ↔
      1 < |u + x / h y| := by
    rw [← norm_sq_gt, join_add, join_norm, show h y * u + x = h y * (u + x / h y) by field_simp,
      he, ← Real.norm_eq_abs, ← norm_sq_gt, Real.norm_eq_abs, sq_abs]
    simpa only [mul_zero] using
      (mul_lt_mul_iff_right₀ (sq_pos_of_pos hp) (b := 1 - (u + x / h y) ^ 2) (c := 0))
  simp only [zeroKernel, Set.indicator, Set.mem_ofPred_eq, ht, hm, mul_ite, mul_zero]

theorem Izero_fiber (x : ℝ) (y : Euc n) :
    (∫ u : ℝ, zeroKernel (EuclideanSpace.single 0 x) (join (u, y))) =
      halfLength y ^ 2 * Scalar.Izero (x / halfLength y) := by
  change _ = h y ^ 2 * Scalar.Izero (x / h y)
  by_cases hy : y ∈ base n
  · have hp := hpos hy
    have hs := Measure.integral_comp_mul_left
      (fun u => zeroKernel (EuclideanSpace.single 0 x) (join (u, y))) (h y)
    simp_rw [zeroKernel_scaled x hy] at hs
    rw [integral_const_mul, integral_indicator (measurableSet_lt measurable_const (by fun_prop)),
      abs_of_pos (inv_pos.mpr hp), smul_eq_mul] at hs
    rw [sq, mul_assoc]
    exact (inv_mul_eq_iff_eq_mul₀ hp.ne').mp hs.symm
  have hz (u : ℝ) : f (join (u, y)) = 0 := congrFun (missed .mass x hy) u
  simp [zeroKernel, Set.indicator, hz, hzero hy]

/-- The split mass kernel dominates the moving-domain integrand. -/
theorem zeroKernel_split_integrable (x : ℝ) (n : ℕ) :
    Integrable (fun p : ℝ × Euc n => zeroKernel (EuclideanSpace.single 0 x) (join p))
      (volume.prod volume) := by
  have hs : MeasurableSet {p : ℝ × Euc n | 1 < ‖join p + EuclideanSpace.single 0 x‖} :=
    measurableSet_lt measurable_const ((join_preserving.measurable.add measurable_const).norm)
  exact (split_integrable .mass x n).indicator hs

theorem weighted_Izero_integrable (x : ℝ) (n : ℕ) :
    Integrable (fun y : Euc n => halfLength y ^ 2 * Scalar.Izero (x / halfLength y)) := by
  simp_rw [← Izero_fiber]
  exact (zeroKernel_split_integrable x n).integral_prod_right

theorem Izero_axis (x : ℝ) (n : ℕ) :
    Izero (EuclideanSpace.single (0 : Fin (n+1)) x) =
      ∫ y : Euc n, halfLength y ^ 2 * Scalar.Izero (x / halfLength y) := by
  rw [Izero_eq, ← join_preserving.integral_comp join_embedding]
  refine (integral_prod_symm _ (zeroKernel_split_integrable x n)).trans ?_
  simp_rw [Izero_fiber]

theorem Iminus_eq_total (z : Euc n) : Iminus z = total .inside z :=
  (total_inside z).symm

theorem Iplus_eq_total (z : Euc n) : Iplus z = total .outside z :=
  (total_outside z).symm

theorem scalar_inside (x : ℝ) : total .inside x = Scalar.Iminus x := by
  rw [total_inside]
  simp only [ceMinus, ceI, Scalar.Iminus, Scalar.kernel, Scalar.f, Real.norm_eq_abs, sq_abs]

theorem scalar_outside (x : ℝ) : total .outside x = Scalar.Iplus x := by
  rw [total_outside]
  simp only [cePlus, ceI, Scalar.Iplus, Scalar.kernel, Scalar.f, Real.norm_eq_abs, sq_abs]

/-- Outside the base ball the squared half-length vanishes. -/
theorem total_axis (m : Part) (x : ℝ) (n : ℕ) :
    total m (EuclideanSpace.single (0 : Fin (n+1)) x) =
      ∫ y : Euc n, halfLength y ^ 2 * total m (x / halfLength y) := by
  rw [disintegrate]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  rw [hzero hy, zero_pow (by decide : 2 ≠ 0), zero_mul]

/-- The coefficients are applied separately after disintegration of each term. -/
theorem W_axis (x : ℝ) (n : ℕ) :
    W (EuclideanSpace.single (0 : Fin (n+1)) x) =
      ∫ y : Euc n, halfLength y ^ 2 * Scalar.W (x / halfLength y) := by
  have hint (m : Part) :
      Integrable (fun y : Euc n => halfLength y ^ 2 * total m (x / halfLength y)) :=
    weighted_int m x n
  have hm := (hint .inside).const_mul (5 / 2 : ℝ)
  have hz := (weighted_Izero_integrable x n).const_mul (3 / 2 : ℝ)
  have hp := (hint .outside).const_mul (5 * π / (3 * √2))
  rw [W, Iminus_eq_total, Iplus_eq_total, total_axis, total_axis, Izero_axis,
    ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub hm hz, ← integral_add (hm.sub' hz) hp]
  apply integral_congr_ae
  filter_upwards with y
  rw [scalar_inside, scalar_outside, Scalar.W]
  ring

/-- Orthogonal changes of variables preserve all three terms, including
the translated exterior condition. -/
theorem W_isRadial : Function.IsRadial (W (n := n)) := by
  rw [Function.isRadial_iff_comp_linearIsometryEquiv]
  intro e
  funext z
  have hcomp (g : Euc n → ℝ) : (∫ p, g (e p)) = ∫ p, g p :=
    e.measurePreserving.integral_comp e.toMeasurableEquiv.measurableEmbedding g
  have ht (m : Part) : total m (e z) = total m z := by
    rw [total, ← hcomp, total]
    simp only [ChordAverage.kernel, ← map_add, e.norm_map]
  have hz : Izero (e z) = Izero z := by
    rw [Izero_eq, ← hcomp, Izero_eq]
    simp only [zeroKernel, Set.indicator, Set.mem_ofPred_eq, f, ← map_add, e.norm_map]
  change W (e z) = W z
  simp only [W, Iminus_eq_total, Iplus_eq_total, ht, hz]

theorem W_first_axis (z : Euc (n+1)) :
    W z = W (EuclideanSpace.single (0 : Fin (n+1)) ‖z‖) := by
  apply W_isRadial
  simp [EuclideanSpace.single]

variable {q : ℕ}

theorem W_disintegrate (hq : 2 ≤ q) (z : Euc (q-1)) :
    W z = ∫ y : Euc (q-2), halfLength y ^ 2 * Scalar.W (‖z‖ / halfLength y) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, q = k + 2 := ⟨q - 2, by omega⟩
  exact (W_first_axis (n := k) z).trans (W_axis ‖z‖ k)

theorem J_eq (hq : 2 ≤ q) : J (q-1) = chordVolume q * (π / 2) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, q = k + 2 := ⟨q - 2, by omega⟩
  change (∫ p : Euc (k+1), √(1 - ‖p‖ ^ 2)) = _
  rw [denominator, mass_eq, chordVolume, Nat.cast_add, Nat.cast_ofNat]
  rfl

theorem J_pos (hq : 2 ≤ q) : 0 < J (q-1) := by
  rw [J_eq hq]
  exact mul_pos (chordVolume_pos hq) (by positivity)

/-- The normalized transverse weight in Lemma B4.2, including the single
chord in dimension one. -/
theorem W_div_J (hq : 2 ≤ q) (z : Euc (q-1)) :
    W z / J (q-1) =
      (∫ y : Euc (q-2), halfLength y ^ 2 * Scalar.W (‖z‖ / halfLength y)) /
        (chordVolume q * (π / 2)) := by
  rw [W_disintegrate hq, J_eq hq]

/-- The energy bound before averaging over coordinate axes. -/
theorem W_div_J_energy (hq : 2 ≤ q) (z : Euc (q-1)) {t : ℝ} (ht : 0 < t) :
    W ((√t)⁻¹ • z) / J (q-1) ≤
      ∫ h, ∫ r, ‖z‖ ^ 2 / (‖z‖ ^ 2 + t * h ^ 2 * r) ∂Scalar.rho ∂chordLaw q := by
  rw [W_div_J hq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr ht)),
    inv_mul_eq_div]
  exact weighted_scalar_energy hq (norm_nonneg z) ht

end Stacks.Chord
end
