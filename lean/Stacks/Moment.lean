-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.MomentBounds
public import Stacks.MomentMixture

@[expose] public section
noncomputable section

open Drum Real
namespace Stacks.Moment

open MeasureTheory

variable (A : Domain) {q : ℕ}

/-- The two moment bounds in Proposition B5.1 in the exceptional dimension. -/
theorem moments_two : a A 2 ^ 2 ≤ 610 ∧ a A 2 * b A 2 ≤ 74 :=
  ⟨(a_sq_two A).le, (ab_two A).le⟩

/-- The two moment bounds in Proposition B5.1 for dimensions at least three. -/
theorem moments_ge_three (hq : 3 ≤ q) :
    a A q ^ 2 ≤ 691 ∧ a A q * b A q ≤ 52 :=
  ⟨(a_sq_ge_three A hq).le, (ab_ge_three A hq).le⟩

/-- Proposition B5.1, moment estimates at unit frequency. Here M, a and b
are the explicit spectral sums with the published mixture moments inserted. -/
theorem moments (hq : 2 ≤ q) :
    M A q 0 ≤ 1 - x A q ∧
    a A q ^ 2 ≤ (if q = 2 then 610 else 691) ∧
    a A q * b A q ≤ (if q = 2 then 74 else 52) := by
  refine ⟨M_zero A hq, ?_⟩
  rcases hq.eq_or_lt with rfl | hq
  · simpa using moments_two A
  · simpa only [ite_eq_right (ne_of_gt hq)] using moments_ge_three A hq

/-- The same estimates with the first and reciprocal moments written as
the defining iterated integrals. Only the two chord and two scale moments
are required for the identification. -/
theorem mu_moments (hq : 2 ≤ q) {ν ρ : Measure ℝ} (hm : MixtureMoments q ν ρ) :
    let u := mu A q ν ρ (fun l => l) / R A q
    let v := mu A q ν ρ (fun l => l⁻¹) / R A q
    M A q 0 ≤ 1 - x A q ∧
    u ^ 2 ≤ (if q = 2 then 610 else 691) ∧
    u * v ≤ (if q = 2 then 74 else 52) := by
  dsimp only
  rw [mu_first A hq hm, mu_reciprocal A hq hm]
  exact moments A hq

end Stacks.Moment
end
