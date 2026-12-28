-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.TubesWave

@[expose] public section

noncomputable section
namespace Stacks.Tubes

open Drum MeasureTheory Set
open scoped ContDiff ENNReal RealInnerProductSpace

open Real Filter Topology
open Drum.IntervalGrid (axis)

variable {ε a b q M : ℝ}

def cell (a b : ℝ) : Set (Euc 1) := {x | x 0 ∈ Ioo a b}

def packet (a b q ε : ℝ) (x : Euc 1) : ℝ := wave a b q ε (axis.symm x)

theorem packet_test (he : 0 < ε) (hq : q*(b-a) = π) :
    packet a b q ε ∈ testFunctions (cell a b) := by
  have hs : tsupport (packet a b q ε) ⊆ cell a b := by
    intro x hx
    by_contra hn
    refine (show x ∉ tsupport (packet a b q ε) from ?_) hx
    rw [notMem_tsupport_iff_eventuallyEq]
    have hn' : axis.symm x ∉ Ioo a b := hn
    exact (wave_outside he hq hn').comp_tendsto axis.symm.continuous.continuousAt
  refine ⟨(wave_smooth he hq).comp axis.symm.toContinuousLinearEquiv.contDiff, ?_, hs⟩
  refine ((isCompact_Icc (a := a) (b := b)).image axis.continuous).of_isClosed_subset
    (isClosed_tsupport _) ?_
  exact fun x hx => ⟨axis.symm x, Ioo_subset_Icc_self (hs hx), axis.apply_symm_apply x⟩

theorem packet_mass (hab : a < b) (he : 0 < ε) (hq : q*(b-a) = π) :
    mass (packet a b q ε) = ∫ t in a..b, wave a b q ε t ^ 2 := by
  rw [mass, ← IntervalGrid.integral_axis, intervalIntegral.integral_of_le hab.le,
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  · simp only [packet, LinearIsometryEquiv.symm_apply_apply]
  intro t ht
  have h := (wave_outside he hq (fun h => ht (Ioo_subset_Ioc_self h))).eq_of_nhds
  simp [h]

theorem packet_energy (hab : a < b) (he : 0 < ε) (hq : q*(b-a) = π) :
    energy (packet a b q ε) = ∫ t in a..b, deriv (wave a b q ε) t ^ 2 := by
  have hd (t : ℝ) : pd 0 (packet a b q ε) (axis t) = deriv (wave a b q ε) t := by
    have h := IntervalGrid.deriv_axis (packet_test he hq) t
    simp only [packet, LinearIsometryEquiv.symm_apply_apply] at h
    exact h.deriv.symm
  rw [energy, ← IntervalGrid.integral_axis, intervalIntegral.integral_of_le hab.le,
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  · simp [gradSq, hd]
  intro t ht
  have h := wave_outside he hq (fun h => ht (Ioo_subset_Ioc_self h))
  simp [h.deriv_eq]

theorem change_phase (hq : q*(b-a) = π) (hp : 0 < q) (f : ℝ → ℝ) :
    (∫ t in a..b, f (q*(t-a))) = q⁻¹ * ∫ u in (0:ℝ)..π, f u := by
  rw [intervalIntegral.integral_comp_sub_right (fun t => f (q*t)),
    intervalIntegral.integral_comp_mul_left f hp.ne', sub_self, mul_zero, hq, smul_eq_mul]

theorem packet_mass_lower (hab : a < b) (he : 0 < ε) (hq : q*(b-a) = π) (hp : 0 < q) :
    (b-a)/2 - (b-a)*(4*ε) ≤ mass (packet a b q ε) := by
  have hi : Continuous (fun t => sin (q*(t-a)) ^ 2) := by fun_prop
  have hj := (wave_smooth he hq).continuous.pow 2
  have h := intervalIntegral.integral_mono_on_of_le_Ioo hab.le
    ((hi.sub (continuous_const (y := 4*ε))).intervalIntegrable _ _ (μ := volume))
    (hj.intervalIntegrable _ _) (fun _ hx => wave_mass_bound he hp hq hx)
  simp only [Pi.sub_apply, Pi.pow_apply] at h
  rw [intervalIntegral.integral_sub (hi.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const, smul_eq_mul,
    change_phase hq hp (fun u => sin u ^ 2), integral_sin_sq,
    sin_zero, sin_pi, zero_mul, zero_mul] at h
  simp only [sub_zero, zero_add] at h
  rw [packet_mass hab he hq]
  refine le_trans (le_of_eq ?_) h
  rw [← hq]
  field_simp

theorem packet_energy_upper (hab : a < b) (he : 0 < ε) (hq : q*(b-a) = π) (hp : 0 < q) :
    energy (packet a b q ε) ≤ q^2 * ((b-a)/2) := by
  have hi := ((wave_smooth he hq).continuous_deriv (by simp)).pow 2
  have hj : Continuous (fun t => q^2 * cos (q*(t-a)) ^ 2) := by fun_prop
  have h := intervalIntegral.integral_mono_on_of_le_Ioo hab.le
    (hi.intervalIntegrable _ _ (μ := volume)) (hj.intervalIntegrable _ _)
    (fun _ hx => wave_energy_bound he hx)
  rw [intervalIntegral.integral_const_mul, change_phase hq hp (fun u => cos u ^ 2),
    integral_cos_sq, sin_zero, sin_pi, mul_zero, mul_zero] at h
  simp only [sub_zero, zero_add, Pi.pow_apply] at h
  rw [packet_energy hab he hq]
  refine h.trans_eq ?_
  rw [← hq]
  field_simp

/-- A nonzero smooth competitor arbitrarily close to the first sine on one
open cell. The same upper Rayleigh threshold works for every translated cell. -/
theorem cell_trial (hab : a < b) (hp : 0 < q) (hq : q*(b-a) = π) (hM : q^2 < M) :
    ∃ u ∈ testFunctions (cell a b), u ≠ 0 ∧ energy u ≤ M * mass u := by
  have hpos : 0 < M := lt_trans (sq_pos_of_pos hp) hM
  let ε := (M-q^2) / (8*M)
  have he : 0 < ε := div_pos (sub_pos.mpr hM) (by positivity)
  have hmass := packet_mass_lower hab he hq hp
  have hmul : M * ((b-a)/2 - (b-a)*(4*ε)) = q^2 * ((b-a)/2) := by
    unfold ε
    field_simp
    ring
  have hl : q^2 * ((b-a)/2) ≤ M * mass (packet a b q ε) :=
    hmul.symm.trans_le (mul_le_mul_of_nonneg_left hmass hpos.le)
  refine ⟨_, packet_test he hq, ?_, (packet_energy_upper hab he hq hp).trans hl⟩
  intro hz
  have hn : 0 < q^2 * ((b-a)/2) := mul_pos (sq_pos_of_pos hp) (half_pos (sub_pos.mpr hab))
  rw [hz] at hl
  simp [mass] at hl
  exact hn.not_ge hl

end Stacks.Tubes
end
