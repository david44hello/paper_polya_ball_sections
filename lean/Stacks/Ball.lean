-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.StationaryMultiplier

@[expose] public noncomputable section

open MeasureTheory Drum Set
namespace Stacks.Ball
open Stationary
variable {n : ℕ}

/-- The Dirichlet form density in Mathlib frequency coordinates.
The corresponding angular frequency is 2π times the coordinate. -/
def density (v : L2Euc n) (η : Euc n) :=
  ‖(2 * Real.pi) • η‖ ^ 2 * ‖(fourierL2 n v : Euc n → ℂ) η‖ ^ 2

def kinetic (v : L2Euc n) := ∫ η, density v η

/-- Whole-space H¹ with zero extension off S. On an open ball this is the
zero-extension realization of the Dirichlet form domain. -/
def SupportedH1 (S : Set (Euc n)) (v : L2Euc n) : Prop :=
  Integrable (density v) ∧ ∀ᵐ x ∂volume.restrict Sᶜ, (v : Euc n → ℂ) x = 0

def output (S : Set (Euc n)) (a : ℝ) (v : L2Euc n) :=
  ∫ y in S, ‖(ballFourierMultiplier n a v : Euc n → ℂ) y‖ ^ 2

def form (S : Set (Euc n)) (a : ℝ) (v : L2Euc n) :=
  kinetic v - a^2 * ‖v‖^2 + output S a v

def tail (a : ℝ) (v : L2Euc n) :=
  ∫ η : Euc n, max (‖(2 * Real.pi) • η‖ ^ 2 - a ^ 2) 0 *
    ‖(fourierL2 n v : Euc n → ℂ) η‖ ^ 2

/-- Theorem 1.3, equivalence of both formulations for the full energy space. -/
theorem formulations {S : Set (Euc n)} (hS : MeasurableSet S)
    (a : ℝ) {v : L2Euc n} (hv : SupportedH1 S v) :
    0 < form S a v ↔ output Sᶜ a v < tail a v := by
  have h := energy_pos_iff_compl_lt_high_freq hS a v hv.1
  rw [norm_sq_indicatorL2] at h
  exact h

/-- At cutoff zero strictness follows just from the Fourier multiplier
for the gradient. The origin is a null set in positive dimension. -/
theorem zero_cutoff (hn : 1 ≤ n) {S : Set (Euc n)}
    {v : L2Euc n} (hv : SupportedH1 S v) (hne : v ≠ 0) : 0 < form S 0 v := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have hkin : 0 < kinetic v := by
    by_contra! h
    have hp : ∀ η, 0 ≤ density v η := fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have he : (∫ η, density v η) = 0 := le_antisymm h (integral_nonneg hp)
    have hz := (integral_eq_zero_iff_of_nonneg hp hv.1).mp he
    apply hne
    apply (fourierL2 n).injective
    rw [map_zero]
    apply Lp.ext
    have h0 : ∀ᵐ η : Euc n, η ≠ 0 := by
      rw [ae_iff]
      simp
    filter_upwards [hz, h0, Lp.coeFn_zero ℂ 2
      (volume : Measure (Euc n))] with η hη hne' hzero
    have hw : 0 < ‖(2 * Real.pi) • η‖ :=
      norm_pos_iff.mpr (smul_ne_zero (by positivity) hne')
    have hm : ‖(fourierL2 n v : Euc n → ℂ) η‖ ^ 2 = 0 :=
      (mul_eq_zero.mp hη).resolve_left (pow_ne_zero 2 hw.ne')
    rw [hzero]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hm)
  have ho : 0 ≤ output S 0 v := integral_nonneg fun _ => sq_nonneg _
  unfold form
  linarith

/-- Strict section inequality in positive transverse dimension n. -/
def Estimate (n : ℕ) : Prop :=
  ∀ (c : Euc n) (r a : ℝ), 0 < r → 0 ≤ a → ∀ v : L2Euc n,
    SupportedH1 (Metric.ball c r) v → v ≠ 0 → 0 < form (Metric.ball c r) a v

end Stacks.Ball
