-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Stacks.Domains
public import Drum.Proofs.Heat
public import Drum.Proofs.UpperTrial

@[expose] public section
open Drum
namespace Stacks.Domain

/-- The positive-order comparison from the companion on Riesz means,
Theorem 3.2, in the volume units of Section B2. -/
theorem means (A : Domain) {k γ r : ℝ} (hk : 0 < k) (hγ : 1 ≤ γ) (hr : 0 < r) :
    A.loss (timeScale A.dim γ k) ≤ A.meanDeficit γ k ∧
    A.meanDeficit γ k ≤ (1 + 6 * timeScale A.dim γ k / r) * A.loss r := by
  have hh := heatComparison_proof sharpMultiplier_proof projectionEstimate_proof
    upperTrial_proof A.hd A.good hk hγ
  have he : A.meanDeficit γ k = freq A.carrier γ k := by
    simp only [meanDeficit, size, freq, riesz, ite_eq_right (show γ ≠ 0 by linarith)]
  rw [he]
  exact ⟨hh.1, hh.2.1 r hr⟩

theorem loss_positive (A : Domain) {s : ℝ} (hs : 0 < s) : 0 < A.loss s :=
  Drum.loss_pos A.hd A.good hs

theorem fraction_positive (A : Domain) {s : ℝ} (hs : 0 < s) : 0 < A.fraction s :=
  div_pos (A.loss_positive hs) A.size_pos

end Stacks.Domain
