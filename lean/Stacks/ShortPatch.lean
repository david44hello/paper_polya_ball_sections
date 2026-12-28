-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.WindowGradient

@[expose] public noncomputable section
open Drum Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal

namespace Stacks.Short
open Stretch
variable {d : ℕ}

/-- A single smooth problem in physical coordinates, with the local defining
function expressed in radius units. The spectra are at the original cutoff. -/
structure Problem (d : ℕ) (σ : ℝ) where
  D : Set (Euc d)
  domain : IsBoundedPosOpen D
  k : ℝ
  positive : 0 < k
  spectrum : Patch.Spectrum D k
  finite : μH[((d-1 : ℕ) : ℝ)] (frontier D) < ⊤
  a : Euc d
  r : ℝ
  pos : 0 < r
  ψ : Euc d → ℝ
  smooth : ContDiff ℝ ∞ ψ
  bound : ∀ z, ψ z ^ 2 ≤ 1
  support : tsupport ψ ⊆ Metric.ball a (5*σ*r)
  f : Euc d → ℝ
  regular : ContDiff ℝ ∞ f
  side : ∀ z, a + r • z ∈ D ↔ 0 < f z
  transverse : ∀ z : Euc d, ‖z‖ ≤ 6*σ → a + r • z ∈ frontier D → 1/4 ≤ ‖fderiv ℝ f z‖

namespace Problem
variable {σ : ℝ} (B : Problem d σ)

def error :=
  (∫ z in B.D, B.ψ z ^ 2 * B.spectrum.ρ z) - c d * B.k^d * (∫ z in B.D, B.ψ z ^ 2) +
    c (d-1) / 4 * B.k^(d-1) * (unitBallVol (d-1) / 2^(d-1) *
      ∫ z in frontier B.D, B.ψ z ^ 2 ∂μH[((d-1 : ℕ) : ℝ)])

def cutoff (z : Euc d) := B.ψ (B.a + (σ * B.r) • z)

def Uniform (P : ℕ → Problem d σ) : Prop :=
  (∀ n : ℕ, ∃ C : ℝ, ∀ᶠ j in atTop, ∀ z : Euc d, ‖z‖ ≤ 1 →
    ‖iteratedFDeriv ℝ n (P j).f z‖ ≤ C) ∧
  (∀ n : ℕ, ∃ C : ℝ, ∀ᶠ j in atTop, ∀ z : Euc d, ‖z‖ ≤ 5 →
    ‖iteratedFDeriv ℝ n (P j).cutoff z‖ ≤ C)

end Problem

/-- The short-time spectral estimate still required on the uniform local data. -/
def Estimate (d : ℕ) : Prop :=
  ∀ σ : ℝ, 0 < σ → 20*σ ≤ 1 → ∀ P : ℕ → Problem d σ, Problem.Uniform P →
    Tendsto (fun j => (P j).k * (P j).r) atTop atTop →
      ∃ C : ℝ, ∀ᶠ j in atTop, |(P j).error| ≤ C * ((P j).k * (P j).r)^(d-1)

variable {x : ℕ → Test d} {U : Stretch.Domain d} (A : Atlas x U)

def patch (j : ℕ) (i : Fin (A.P j).n) : Problem d A.σ where
  D := (x j).D
  domain := (x j).domain
  k := (x j).k
  positive := (x j).hk
  spectrum := (A.grid j).frame.spec
  finite := wall_finite _ (A.limit.members j)
  a := (A.grid j).frame.net.c i
  r := (A.grid j).frame.radius i
  pos := (A.grid j).frame.radius_pos i
  ψ := (A.grid j).frame.net.ψ i
  smooth := (A.grid j).frame.net.smooth i
  bound := (A.grid j).frame.net.bound i
  support := by
    let Q := A.grid j
    rw [mul_assoc,← congrArg (· * Q.frame.radius i) Q.factor]
    exact Q.frame.net.support i
  f := (A.grid j).scaled i
  regular := (A.grid j).scaled_smooth i
  side := (A.grid j).side i
  transverse _ := (A.grid j).gradient_bound i

theorem patch_cutoff (j : ℕ) (i : Fin (A.P j).n) :
    (patch A j i).cutoff = (A.P j).ψ i ∘ (A.grid j).frame.net.point i := by
  let Q := A.grid j
  funext z
  change Q.frame.net.ψ i (Q.frame.net.c i + (A.σ * Q.frame.radius i) • z) = _
  rw [← congrArg (· * Q.frame.radius i) Q.factor]
  rfl

theorem large (h : Estimate d) : A.Large := by
  intro φ hφ i ht
  let P := fun n => patch A (φ n) (i n)
  have hu : Problem.Uniform P := by
    constructor
    · intro n
      obtain ⟨C,_,hc⟩ := A.derivatives n
      exact ⟨C,(hφ.tendsto_atTop.eventually hc).mono fun j hj => hj (i j)⟩
    · intro n
      obtain ⟨C,hc⟩ := A.smooth n
      refine ⟨C,Eventually.of_forall fun j => ?_⟩
      unfold P
      rw [patch_cutoff]
      exact hc _ _
  have hl : 20 * A.σ ≤ 1 := by
    linarith [A.size.small,mul_nonneg A.size.pos.le A.size.smooth]
  obtain ⟨C,hC⟩ := h A.σ A.size.pos hl P hu ht
  refine ⟨C,Eventually.frequently (hC.mono fun j hj => ?_)⟩
  have hp := pow_pos (mul_pos (P j).positive (P j).pos) (d-1)
  change |(P j).error / ((P j).k * (P j).r)^(d-1)| ≤ C
  rwa [abs_div,abs_of_pos hp,div_le_iff₀ hp]

end Stacks.Short
