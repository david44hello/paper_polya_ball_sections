-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.MicroTimePair

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Packets Stacks.Billiard Metric
open scoped ContDiff RealInnerProductSpace FourierTransform
namespace Stacks.Micro
variable {d : ℕ} {E : Set (Euc d)} {r C : ℝ}
    {A R : ℕ → ℝ} {μ : Measure (Phase d)} {ν : Measure (Impact d)}
    {P Q : ℕ → (ℝ → ℝ) → ℝ → ℝ}
    {F : MovingFrame d} {g q : ℕ → ℝ → Euc d → ℂ} {φ : ℕ → ℕ}

variable {I : Finset ℕ} {L : ℕ → ℝ} {u z : ℕ → Euc d → ℝ}
    {v w : Euc d → ℝ} {a M : ℝ} {ψ : ℝ → ℝ} {σ : Measure (Euc d)}

def realPower (σ : Measure (Euc d)) (I : Finset ℕ) (u : ℕ → Euc d → ℝ) (c : ℕ → ℝ) :=
  ∫ x, linear I c u x ^ 2 ∂σ

def timePower (σ : Measure (Euc d)) (ψ : ℝ → ℝ) (a : ℝ) (U : ℝ → Euc d → ℂ) (τ : ℝ) :=
  ∫ x, ‖localizedFT ψ a U τ x‖ ^ 2 ∂σ

theorem real_integrable (hu : ∀ i ∈ I, MemLp (u i) 2 σ) (c : ℕ → ℝ) :
    Integrable (fun x => linear I c u x ^ 2) σ := by
  have hm : MemLp (linear I c u) 2 σ :=
    memLp_finsetSum I (f := fun i x => c i * u i x) fun i hi => (hu i hi).const_mul _
  exact hm.integrable_sq

theorem timePower_le (hu : ∀ i ∈ I, MemLp (u i) 2 σ) (hz : ∀ i ∈ I, MemLp (z i) 2 σ)
    (hψ : Weight ψ) (a τ : ℝ) :
    let b := fun i => toneFT ψ a (L i) τ
    let p := fun i => (b i).re
    let q := fun i => (b i).im
    timePower σ ψ a (pulseSum I L u z) τ ≤ 2 *
      ((realPower σ I u p + realPower σ I z p) + (realPower σ I u q + realPower σ I z q)) := by
  intro b p q
  have hp := real_integrable hu p
  have hq := real_integrable hz p
  have hs := real_integrable hu q
  have ht := real_integrable hz q
  unfold timePower realPower
  erw [← integral_add hp hq,← integral_add hs ht,
    ← integral_add (hp.add hq) (hs.add ht),← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    (((hp.add hq).add (hs.add ht)).const_mul _) (.of_forall fun x => ?_)
  dsimp only
  rw [localizedFT_sum hψ]
  exact paired_controls b x

end Stacks.Micro
