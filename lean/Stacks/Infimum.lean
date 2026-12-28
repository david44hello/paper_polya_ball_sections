-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.InfimumLimits
public import Stacks.InfimumEndpoint

@[expose] public section

noncomputable section
namespace Stacks.Infimum

open Drum MeasureTheory Filter Set Topology Stacks.Stretch
open scoped ENNReal ContDiff
open Classical

/-!
# Exact limiting remainder

The charts of `Frame` include arbitrary orthogonal factors. The number
of required long directions is q, so the threshold uses the q-th largest
axis. The left hand set uses shortest axis one.

`SplitBoxes` selects a frame. It does not give convergence in a prescribed
frame. For the upper bound on the infimum, `scalar_lower` proves the
required one-sided count estimate in *every* prescribed frame using
Cartesian products inside the domain and the variational Dirichlet spectrum.

For the lower bound, `high_diagonal` uses only the scalar boundary
coefficient. After taking a subsequence on which it converges, we keep
the maps and change the frequencies. The resulting finite-frequency
profiles approximate the same coefficient. This avoids any need to
identify the limiting surface integral.

Separately, `scalar_diagonal` identifies the geometric endpoint using
`LinearArea`. The selected profiles have the same finite stretch list.
`orientation_limit` gives the exact high-frequency infimum over the
remaining choice of orientation.
-/

variable {d q : ℕ} {C : Family d}

/-- Proposition A5.1. Both sides have genuine real infima (on the
left for all sufficiently large real cutoffs). Strict positivity is
pointwise on the full, unbounded parameter set of profiles. -/
theorem proposition_A5_1 (tr : LocalPatches d) (box : SplitBoxes d)
    (hc : CompactFamily C) (hq : 1 ≤ q) (hd : q < d) :
    (profiles C q).Nonempty ∧ BddBelow (profiles C q) ∧
    (∀ᶠ L in atTop, (deficits C q L).Nonempty ∧ BddBelow (deficits C q L)) ∧
    Tendsto (fun L : ℝ => sInf (deficits C q L)) atTop (𝓝 (sInf (profiles C q))) ∧
    ((∀ U ∈ C, ∀ F : Frame d, q ≤ F.p → ∀ k : ℝ, 0 < k → 0 < F.profile U k) →
      0 < sInf (profiles C q)) := by
  refine ⟨profile_nonempty hc hq hd, profiles_bdd tr box hc hq hd,
    proper_tails tr box hc hq hd, limit_infimum tr box hc hq hd, ?_⟩
  intro hp
  exact profiles_pos tr box hc hq hd (fun U hu F hf k hk _ => hp U hu F hf k hk)

/-- The same number is the sharp asymptotic coefficient in the gap
inequality at arbitrary original scales. -/
theorem sharp (tr : LocalPatches d) (box : SplitBoxes d)
    (hc : CompactFamily C) (hq : 1 ≤ q) (hd : q < d) :
    IsLUB {a : ℝ | ∃ L : ℝ, ∀ x : Test d, x.U ∈ C → L ≤ x.ratio q → x.Gap a}
      (sInf (profiles C q)) := by
  constructor
  · rintro a ⟨L, hL⟩
    have h : Floor C q L a := fun x hx hr => (x.gap_iff a).mp (hL x hx hr)
    exact le_csInf (profile_nonempty hc hq hd) (lower_of_tests hc hq (h.lower le_rfl))
  intro b hb
  by_contra! hn
  obtain ⟨a, h1, h2⟩ := exists_between hn
  obtain ⟨L, hL⟩ := floor_below tr box hc hq hd h2
  exact h1.not_ge (hb ⟨L, fun x hx hr => (x.gap_iff a).mpr (hL x hx hr)⟩)

end Stacks.Infimum
end
