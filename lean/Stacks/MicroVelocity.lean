-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.MicroEnergyNorm

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Metric
open scoped ContDiff RealInnerProductSpace FourierTransform
namespace Stacks.Micro
variable {d : ℕ} {ψ : ℝ → ℝ} {A C δ l τ : ℝ}

variable {E : Set (Euc d)} {r : ℝ} {I : Finset ℕ} {L : ℕ → ℝ} {u f : ℕ → Euc d → ℝ}
    {M : ℝ} {Q : (ℕ → ℝ) → ℝ}

def speedField (I : Finset ℕ) (L : ℕ → ℝ) (u : ℕ → Euc d → ℝ) (t : ℝ) :=
  linear I (fun i => -Real.sin (L i*t)*L i) u

theorem oscillate_deriv (t : ℝ) (x : Euc d) :
    HasDerivAt (fun s => oscillate I L u s x) (speedField I L u t x) t := by
  have hh i : HasDerivAt (fun s => Real.cos (L i*s) * u i x)
      (-Real.sin (L i*t)*L i*u i x) t := by
    simpa only [mul_one] using (((hasDerivAt_id' t).const_mul (L i)).cos.mul_const (u i x))
  exact HasDerivAt.fun_sum (fun i _ => hh i)

structure EnergyControl (I : Finset ℕ) (L : ℕ → ℝ) (u f : ℕ → Euc d → ℝ)
    (A C : ℝ) : Prop where
  mass_bound : ∀ t, mass (oscillate I L u t) ≤ C
  source : ∀ t, mass (oscillate I L f t) ≤ C*A^2
  velocity : ∀ t, mass (speedField I L u t) ≤ 4*C*A^2
  gradient : ∀ t, kinetic I L u f (fun i => Real.cos (L i*t)) ≤ 35*C*A^2

theorem Component.control (H : Component E r A C I L u f) (hA : 1 ≤ A)
    (hl : ∀ i ∈ I, L i ∈ Icc (A/2) (2*A)) :
    EnergyControl I L u f A C := by
  have hc (t : ℝ) (i) (_ : i ∈ I) : |Real.cos (L i*t)| ≤ 1 := Real.abs_cos_le_one _
  refine ⟨fun t => (H.size _ (hc t)).1,fun t => (H.size _ (hc t)).2,?_,
    fun t => H.energy hA hl _ (hc t)⟩
  intro t
  have he (i) (hi : i ∈ I) : |-Real.sin (L i*t) * L i| ≤ 2*A := by
    have hn : 0 ≤ L i := (show 0 ≤ A/2 by positivity).trans (hl _ hi).1
    rw [abs_mul,abs_neg,abs_of_nonneg hn]
    exact (mul_le_of_le_one_left hn (Real.abs_sin_le_one _)).trans (hl _ hi).2
  exact ((H.weighted (by positivity : 0 < 2*A) _ he).1).trans_eq (by ring)

end Stacks.Micro
