-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.AbelDerivative
public import Stacks.AbelPowerLaw
public import Stacks.AbelLimits
public import Stacks.AbelCoordinates

/-!
# A criterion for one long direction

* `Density.convex` derives convexity of the Abel integral from its density.
  `Density.abel_derivative` also identifies its derivative almost everywhere.
* `strict_real` compares the actual section Riesz means to the volume term.
  `Sections.profile` states positivity in frame coordinates.
* `proposition_A6_1_real` gives the uniform conclusion with the two spectral
  inputs `FixedPatches` and `FixedBrackets`. Both use this one fixed splitting.
* `Powers.law` verifies the example's radius law, including the endpoint cases
  of the parameter inequalities. Smoothness remains a separate hypothesis.
-/

@[expose] public section

noncomputable section
namespace Stacks.Abel

open MeasureTheory Filter Set Topology
open scoped ENNReal

open Drum Stretch

/-- Proposition A6.1, conditional on the local spectral patch estimates and
the outer box brackets for this splitting. The positive deficit and the
stretch threshold are independent of the frequency. -/
theorem proposition_A6_1 {d : ℕ} {F : Frame d} {V : Stretch.Domain d}
    {K : Stretch.Domain F.m} {r : Euc F.p → ℝ} {w : ℝ → ℝ}
    (ho : Orthogonal F) (hV : Smooth V) (h : Sections F V K r w)
    (tr : FixedPatches F V) (box : FixedBrackets F V) :
    ∃ L₀ ε : ℝ, 1 ≤ L₀ ∧ 0 < ε ∧ ∀ L ≥ L₀, ∀ k : ℝ, 0 < k →
      count (stretch F L '' V) k ≤ c d * vol (stretch F L '' V) * k^d -
        ε * (vol (stretch F L '' V) * k^d) / (1 + k) := by
  by_contra! hn
  choose L hL k hk hf using fun j : ℕ =>
    hn (j+1) (1 / (j+1 : ℝ)) (by simp) (by positivity)
  have hd : 2 ≤ d := by have := F.dim; have := F.hm; have := F.hp; omega
  have hge : ∀ j, 1 ≤ L j := fun j => le_trans (by simp : (1 : ℝ) ≤ j+1) (hL j)
  let x : ℕ → Test d := fun j =>
    ⟨hd, V, hV.1, linear F (zero_lt_one.trans_le (hge j)), k j, hk j⟩
  have ha : Along F V x L :=
    ⟨hge, fun _ => rfl, fun _ => rfl, tendsto_atTop_mono
      (fun j => le_trans (by simp : (j : ℝ) ≤ j+1) (hL j)) tendsto_natCast_atTop_atTop⟩
  apply ha.impossible ho hV h tr box
  apply small_of_diagonal
  intro j
  unfold Test.Gap
  rw [ha.short ho, one_mul, ha.image]
  exact (hf j).not_ge

/-- Real-height form of Proposition A6.1. The identity of measures is
global, so the density on the open interval accounts for all the mass.
The upper bound on the radius follows from this identity and positivity. -/
theorem proposition_A6_1_real {m : ℕ} (hm : 0 < m) (C : Slabs.Chart m)
    {V : Stretch.Domain (m+1)} {K : Stretch.Domain m} {r w g : ℝ → ℝ}
    (hV : Smooth V) (ho : IsOpen K) (hb : Bornology.IsBounded K) (hne : K.Nonempty)
    (hr : AEMeasurable r (heightMeasure C V)) (hp : ∀ᵐ y ∂heightMeasure C V, 0 < r y)
    (hs : ∀ᵐ y ∂heightMeasure C V, ∃ q, slice C V y = translateSet (dilateSet (r y) K) q)
    (hw : AEMeasurable w (volume.restrict (Ioo 0 1)))
    (hn : ∀ᵐ s ∂volume.restrict (Ioo 0 1), 0 ≤ w s)
    (he : (heightMeasure C V).map (fun y => (r y)^2) =
      (volume.restrict (Ioo 0 1)).withDensity (fun s => ENNReal.ofReal (w s)))
    (hg : AntitoneOn g (Ioo 0 1))
    (hrep : ∀ᵐ s ∂volume.restrict (Ioo 0 1), √((1-s)/s) * w s = g s)
    (tr : FixedPatches (frame hm C) V) (box : FixedBrackets (frame hm C) V) :
    ∃ L₀ ε : ℝ, 1 ≤ L₀ ∧ 0 < ε ∧ ∀ L ≥ L₀, ∀ k : ℝ, 0 < k →
      count (axial C L '' V) k ≤ c (m+1) * vol (axial C L '' V) * k^(m+1) -
        ε * (vol (axial C L '' V) * k^(m+1)) / (1 + k) := by
  have := heightMeasure_finite hm C hV.1
  have h := sections_of_chart hm ⟨ho, hb, ho.measure_pos volume hne⟩
    (Law.of_map hr hp hw hn he hg hrep) hs
  simpa only [stretch_frame] using proposition_A6_1 (frame_orthogonal hm C) hV h tr box

end Stacks.Abel
end
