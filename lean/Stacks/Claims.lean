-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.Compression
public import Stacks.Sectors
public import Stacks.Profile
public import Stacks.Center
public import Stacks.Iso
public import Stacks.Transfer

@[expose] public noncomputable section
open Drum
namespace Stacks
open Stationary RadialVariationalModel

/-- Theorem 1.1. The remaining inputs are those of the section estimate.
The passage to the closed count uses finite compressions. -/
theorem theorem_1_1 {d : ℕ} (hd : 2 ≤ d) (D : ℕ → DilationFamily)
    (sec : Ball.Sectors (d-1) D) (rep : ∀ m, 1 ≤ m → Ball.Representation m (D m))
    {U : Set (Euc d)} (hU : IsFiniteVolOpen U) (hS : Ellipsoid.BallSections U) :
    Ellipsoid.StrictCount U ∧ Ellipsoid.StrictEigenvalues U := by
  have est := Ball.theorem_1_3 (by omega : 1 ≤ d-1) D sec rep
  exact (Compression.cardinality est hd U hU hS).conclusions (by omega) hU

/-- Corollary 1.2 with all the dependencies of Theorem 1.1 in dimension three. -/
theorem corollary_1_2_three (D : ℕ → DilationFamily)
    (sec : Ball.Sectors 2 D) (rep : ∀ l, Ball.Representation (2+2*l) (D (2+2*l)))
    {Q : QuadraticForm ℝ (Euc 3)} (hp : Q.PosDef) (z : Euc 3) :
    Ellipsoid.StrictCount (Ellipsoid.formEllipsoid Q z) ∧
    Ellipsoid.StrictEigenvalues (Ellipsoid.formEllipsoid Q z) :=
  Ellipsoid.corollary_three (Compression.cardinality
    (Ball.theorem_1_3_even (by decide) (by decide) D sec rep)) hp z

/-- Reduction of Theorem B1.1 to the Fourier inequalities B3.1 and B4.1.
Both inputs are discharged in `Paper.products`. -/
theorem theorem_B1_1 (weighted : Moment.Weighted) (grad : Moment.Gradient)
    {ι : Type} [Fintype ι] (A : ι → Domain) {U : Domain} (h : U.Product A)
    (hn : 16 ≤ Fintype.card ι) {k : ℝ} (hk : 0 < k) :
    U.loss (U.time k)/1000 ≤ U.deficit k ∧ 0 < U.loss (U.time k)/1000 :=
  Domain.products_of_joint (Moment.matched weighted grad) A h hn hk

/-- Theorem B1.2 with B3.1 and B4.1. The line case is also proved without
these two assumptions in Domain.theorem_B1_2_line. -/
theorem theorem_B1_2 (weighted : Moment.Weighted) (grad : Moment.Gradient)
    {U A B : Domain} (hp : 2 ≤ A.dim) (hs : U.Splits A B) {k : ℝ} (hk : 0 < k) :
    let X := B.size * A.loss (U.time k)
    let Y := A.size * B.loss (U.time k)
    ((∀ u : ℝ, 0 < u → u ≤ k → 0 ≤ A.deficit u) → (X+Y)/17 ≤ U.deficit k) ∧
    ((∀ u : ℝ, 0 < u → u ≤ k → -A.meanDeficit 1 u / 2000 ≤ A.deficit u) →
      (X+Y)/24 ≤ U.deficit k) ∧
    (2 ≤ B.dim → max (X-15*Y) (Y-15*X) ≤ U.deficit k) :=
  Domain.stability_of_joint (Moment.matched weighted grad) hp hs hk

/-- Theorem B1.3 with the fixed-axis bound and classical isoperimetry. -/
theorem theorem_B1_3 (axis : Domain.AxisEstimate)
    (isop : ∀ d, 2 ≤ d → Iso.EuclideanIsoperimetry d)
    (A B : Domain) (hq : 2 ≤ B.dim) (e : Euc B.dim) (he : ‖e‖ = 1)
    (hf : B.sectionPerimeter e ≠ ⊤) :
    let P := (B.sectionPerimeter e).toReal
    (32 * P / B.size ≤ A.cheeger →
      ∀ U : Domain, U.Splits A B → ∀ k : ℝ, 0 < k →
        B.size/8 * A.loss (U.time k) ≤ U.deficit k ∧ 0 < B.size/8 * A.loss (U.time k)) ∧
    (∀ (a : ℝ) (ha : 0 < a), a ≤ A.iso * B.size / (32 * P) →
      ∀ U : Domain, U.Splits (Half.dilated A ha) B → ∀ k : ℝ, 0 < k →
        B.size/8 * (Half.dilated A ha).loss (U.time k) ≤ U.deficit k ∧
          0 < B.size/8 * (Half.dilated A ha).loss (U.time k)) :=
  Domain.theorem_B1_3 axis (Iso.isoperimetric isop) A B hq e he hf

end Stacks
