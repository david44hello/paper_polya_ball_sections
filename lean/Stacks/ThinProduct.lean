-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Stacks.SectionBV
public import Stacks.Targets

@[expose] public noncomputable section
namespace Stacks.Paper

/-- The direction-specific estimate for the spectral deficit follows from
the averaged translation bound on the perpendicular sections. -/
theorem fixed_axis : Domain.AxisEstimate :=
  Moment.axis_from_translation SectionBV.ceB_bound

/-- Theorem B1.3, Cheeger criterion. No assumption on the full perimeter
of the second factor is made. -/
theorem thin_products {U A B : Domain} (hU : U.Splits A B)
    (hq : 2 ≤ B.dim) (e : Drum.Euc B.dim) (he : ‖e‖ = 1)
    (hf : B.sectionPerimeter e ≠ ⊤)
    (hh : 32 * (B.sectionPerimeter e).toReal / B.size ≤ A.cheeger)
    {k : ℝ} (hk : 0 < k) :
    B.size/8 * A.loss (U.time k) ≤ U.deficit k ∧ 0 < B.size/8 * A.loss (U.time k) :=
  Domain.thin_axis fixed_axis hU hq he hf hh hk

/-- The explicit scale in Theorem B1.3, using only the classical Euclidean
isoperimetric inequality in dimension at least two. -/
theorem explicit_scale (isop : ∀ d, 2 ≤ d → Iso.EuclideanIsoperimetry d)
    (A B : Domain) (hq : 2 ≤ B.dim) (e : Drum.Euc B.dim) (he : ‖e‖ = 1)
    (hf : B.sectionPerimeter e ≠ ⊤) (a : ℝ) (ha : 0 < a)
    (h : a ≤ A.iso * B.size / (32 * (B.sectionPerimeter e).toReal))
    {U : Domain} (hu : U.Splits (Half.dilated A ha) B) {k : ℝ} (hk : 0 < k) :
    B.size/8 * (Half.dilated A ha).loss (U.time k) ≤ U.deficit k ∧
      0 < B.size/8 * (Half.dilated A ha).loss (U.time k) :=
  (theorem_B1_3 SectionBV.ceB_bound isop A B hq e he hf).2 a ha h U hu k hk

end Stacks.Paper
