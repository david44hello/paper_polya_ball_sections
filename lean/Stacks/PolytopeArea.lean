-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.FlightWeyl
public import Stacks.FacetMeasure

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum
namespace Stacks.Polytope
variable {d M : ℕ}

theorem Body.surface_area (P : Body d M) (hd : 2 ≤ d) : P.surface = Stretch.area P.region := by
  cases d with
  | zero => omega
  | succ d =>
    simp only [Stretch.area,Nat.succ_sub_one]
    exact Facet.surface_eq (by omega) P

/-- Theorem A1.5 in the same surface normalization as the smooth results.
The cutoff is inclusive and the threshold is uniform over the whole family. -/
theorem uniform_expansion (hd : 2 ≤ d) (M : ℕ) :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ (P : Body d M) (k : ℝ),
      0 < k → K ≤ k * P.inradius →
      |(dirichletCount P.region (k^2) : ℝ) - Stretch.c d * vol P.region * k^d +
        Stretch.c (d-1) / 4 * Stretch.area P.region * k^(d-1)| ≤
        ε * Stretch.area P.region * k^(d-1) := by
  intro ε hε
  obtain ⟨K,hK,h⟩ := two_term (M := M) hd ε hε
  refine ⟨K,hK,fun P k hk hk' => ?_⟩
  have ht := h P k hk hk'
  rw [Body.remainder,Body.wall,Body.phase,Body.N,P.surface_area hd] at ht
  simpa only [mul_assoc,Stretch.c,c] using ht

end Stacks.Polytope
