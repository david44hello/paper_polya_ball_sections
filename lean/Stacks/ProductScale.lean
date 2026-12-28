-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.CheegerAbsolute
public import Stacks.ScalePositive

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology


open Drum Real
open scoped ENNReal
namespace Stacks.Paper

/-- The radius of the ball of the same volume yields the sharp lower
bound on the smooth L¹ quotient for any finite-volume open set. -/
theorem cheeger_bound (A : Domain) : A.iso ≤ A.cheeger := by
  have hw : 0 < unitBallVol A.dim := (unitBall_example A.dim).vol_pos
  have hv : 0 < vol A.carrier := A.size_pos
  have he : A.iso = A.dim / volRadius A.carrier := by
    rw [Domain.iso,Domain.size,volRadius,div_eq_mul_inv (A.dim : ℝ),
      ← Real.inv_rpow (div_pos hv hw).le,inv_div]
  obtain ⟨b,hb,hb₀⟩ := Iso.exists_test A
  refine le_csInf ⟨_,b,hb,hb₀,rfl⟩ ?_
  rintro _ ⟨f,hf,hne,rfl⟩
  rw [he,le_div_iff₀ (Iso.mass_pos hf hne)]
  exact Drum.Cheeger.test_bound (Nat.ne_of_gt A.hd) A.good hf

/-- Theorem B1.3, explicit scale including its upper endpoint. The
sharp L¹ inequality follows here from Brunn–Minkowski. -/
theorem dilation (A B : Domain) (hq : 2 ≤ B.dim) (e : Euc B.dim) (he : ‖e‖ = 1)
    (hf : B.sectionPerimeter e ≠ ⊤) (a : ℝ) (ha : 0 < a)
    (h : a ≤ A.iso * B.size / (32 * (B.sectionPerimeter e).toReal))
    {U : Domain} (hu : U.Splits (Half.dilated A ha) B) {k : ℝ} (hk : 0 < k) :
    B.size/8 * (Half.dilated A ha).loss (U.time k) ≤ U.deficit k ∧
      0 < B.size/8 * (Half.dilated A ha).loss (U.time k) :=
  (Domain.theorem_B1_3 fixed_axis cheeger_bound A B hq e he hf).2 a ha h U hu k hk

end Stacks.Paper
