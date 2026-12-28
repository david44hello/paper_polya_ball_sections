-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.SmoothScale

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Packets Stacks.Edges Metric
open scoped ContDiff ENNReal
namespace Stacks.Short
variable {d : ℕ} {σ : ℝ} {P : ℕ → Problem d σ}

variable {D : ℕ → Set (Euc d)} {q : ℕ → ℝ} {v : ℕ → Euc d → ℝ}
  (S : ∀ j, Patch.Spectrum (D j) (q j))

/-- First Riesz mean with the energy variable in the original units.
The scale on the right is equivalent to an O(h^(2-d)) remainder
for the scaled operator -h²Δ−1. -/
def FirstMean (S : ∀ j, Patch.Spectrum (D j) (q j)) (v : ℕ → Euc d → ℝ) :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ j in atTop, ∀ t : ℝ, C ≤ t →
    |(∑ m ∈ (retune (S j) t).active,
        (t^2-dirichletEig0 (D j) m) * (S j).atom (v j) m) -
      (2/((d:ℝ)+2) * leading (D j) (v j) * t^(d+2) -
       2/((d:ℝ)+1) * second (D j) (v j) * t^(d+1))| ≤ C*t^d

theorem FirstMean.shift (H : FirstMean S v) (hq : Tendsto q atTop atTop) :
    ∃ K : ℝ, 0 < K ∧ ∀ L : ℝ, ∀ᶠ j in atTop,
      |meanCount (S j) (v j) (q j+L) -
        (2/((d:ℝ)+2)*leading (D j) (v j)*(q j+L)^(d+2) -
          2/((d:ℝ)+1)*second (D j) (v j)*(q j+L)^(d+1))| ≤ K*(q j)^d := by
  obtain ⟨C,hC,h⟩ := H
  refine ⟨C*2^d,by positivity,fun L => ?_⟩
  filter_upwards [h,hq.eventually (eventually_ge_atTop (C-L)),
    hq.eventually (eventually_ge_atTop L)] with j hj h₁ h₂
  have hp : C ≤ q j + L := by linarith
  have hu := hC.trans_le hp
  rw [mean_sum _ _ hu,mul_assoc C,← mul_pow]
  exact (hj _ hp).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hu.le (by linarith) _) hC.le)

theorem FirstMean.comp (H : FirstMean S v) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    FirstMean (fun j => S (φ j)) (v ∘ φ) := by
  obtain ⟨C,hC,h⟩ := H
  exact ⟨C,hC,hφ.tendsto_atTop.eventually h⟩

theorem units_comp (H : UnitEstimate S) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    UnitEstimate (fun j => S (φ j)) := by
  obtain ⟨C,hC,h⟩ := H
  exact ⟨C,hC,hφ.tendsto_atTop.eventually h⟩

theorem tests_comp (H : TestFamily v) {φ : ℕ → ℕ} (_hφ : StrictMono φ) :
    TestFamily (v ∘ φ) := by
  obtain ⟨K,hK,h⟩ := H.2.smooth
  exact ⟨fun j => H.1 (φ j),fun j => H.2.continuous (φ j),fun j => H.2.bound (φ j),
    fun j => H.2.support (φ j),K,hK,fun j => h (φ j)⟩

/-- These are spectral and wave inputs to the alternative proof.
Their status must be checked separately. -/
def ShortEstimates (d : ℕ) :=
  ∀ σ : ℝ, 0 < σ → 20*σ ≤ 1 → ∀ P : ℕ → Problem d σ,
    Problem.Uniform P → (∀ j, Stretch.Smooth (P j).domainInUnits) →
    ∀ T : ∀ j, Patch.Spectrum (P j).domainInUnits (P j).freq,
      UnitEstimate T ∧ FirstMean T (fun j => (P j).cutoff)

def PacketPropagation (d : ℕ) :=
  ∀ σ : ℝ, 0 < σ → 20*σ ≤ 1 → ∀ P : ℕ → Problem d σ,
    Problem.Uniform P → (∀ j, Stretch.Smooth (P j).domainInUnits) →
    ∀ H : Convergence P, Stretch.NoReturn H.V H.f H.T H.a →
    ∀ T : ∀ j, Patch.Spectrum (P j).domainInUnits (P j).freq,
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ RegularWindow (fun j => T (φ j))

end Stacks.Short
