-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.Claims
public import Stacks.Bounded
public import Stacks.Slabs
public import Stacks.ThinScale
public import Stacks.Tubes
public import Stacks.FaceContact
public import Stacks.SplitBoxes

@[expose] public noncomputable section

namespace Stacks.Paper

section Stretching
open Stretch
variable {d : ℕ} {C : Family d}

/-- Theorem A1.1(1), given the local trace and box-bracketing inputs. -/
theorem theorem_A1_1_two_long (hd : 3 ≤ d) (hc : CompactFamily C)
    (loc : LocalPatches d) (boxes : Splitting.Comparisons d) : Main C 2 :=
  Profile.theorem_A1_1_two_long hd hc (Slabs.slab (by omega)) loc (Splitting.boxes boxes)

/-- Theorem A1.1(2), with the additional cited convex planar bound. -/
theorem theorem_A1_1_convex {C : Family 3} (hc : CompactFamily C) (cv : ConvexFamily C)
    (loc : LocalPatches 3) (boxes : Splitting.Comparisons 3) (tw : PlanarCount) : Main C 1 :=
  Profile.theorem_A1_1_convex hc cv (Slabs.slab (by decide)) loc (Splitting.boxes boxes) tw

/-- Theorem A1.1(3), including the open sets with several components. -/
theorem theorem_A1_1_planar {C : Family 2} (hc : CompactFamily C)
    (loc : LocalPatches 2) (boxes : Splitting.Comparisons 2) : Main C 1 :=
  Stretch.theorem_A1_1_planar hc (Slabs.slab le_rfl) loc (Splitting.boxes boxes)

/-- Theorem A1.1(4), with no restrictions on intermediate singular values. -/
theorem theorem_A1_1_ball (hd : 2 ≤ d) (loc : LocalPatches d) (boxes : Splitting.Comparisons d) :
    Main {ball d} 1 :=
  Profile.theorem_A1_1_ellipsoids hd (Slabs.slab hd) loc (Splitting.boxes boxes)

/-- Theorem A1.2 with independent thresholds for the joint limit. -/
theorem theorem_A1_2 (hc : CompactFamily C) (loc : LocalPatches d) : Joint C :=
  joint loc.traces hc

/-- Theorem A1.4, given the local trace and box-bracketing inputs.
The reverse implication alone is unconditional in `Tubes.converse`. -/
theorem theorem_A1_4 (hd : 2 ≤ d) (loc : LocalPatches d) (boxes : Splitting.Comparisons d) :
    (HalfOrder d ↔ FixedConvex d) ∧ (FixedConvex d ↔ UniformConvex d) :=
  Profile.theorem_A1_4 hd (Slabs.slab hd) loc (Splitting.boxes boxes) (Face.contact d) (Tubes.products hd)

/-- Theorem A1.5, uniform two-term law with a fixed bound on the facet count. -/
theorem theorem_A1_5 {M : ℕ} (hd : 2 ≤ d) (_hM : d+1 ≤ M)
    (loc : Polytope.Localization d M) : Polytope.UniformWeyl d M :=
  Polytope.uniformWeyl_of_localization (by omega) loc

/-- Theorem A1.5, uniform gap and high-index threshold in three dimensions. -/
theorem theorem_A1_5_three {M : ℕ} (hM : 4 ≤ M) (loc : Polytope.Localization 3 M)
    (boxes : Polytope.SectionBracketing M) (tw : PlanarCount) :
    Polytope.UniformWeyl 3 M ∧ Polytope.UniformGap M ∧ Polytope.HighIndex M :=
  Polytope.three_dimensional hM loc boxes (polytope_planar tw)

/-- Corollary A8.1. The ball-section count is used on the limiting image. -/
theorem corollary_A8_1 (hd : 3 ≤ d) (loc : LocalPatches d) (boxes : Splitting.Comparisons d)
    (est : Ball.Estimate (d-1)) : Stable d :=
  Profile.theorem_A8_1 hd (Slabs.slab (by omega)) loc (Splitting.boxes boxes) (Bounded.boundedImages _)
    (Compression.counting est)

end Stretching

/-- Theorem B1.1, given the joint value and gradient bound. -/
theorem theorem_B1_1 (grad : Moment.Gradient)
    {ι : Type} [Fintype ι] (A : ι → Domain) {U : Domain} (h : U.Product A)
    (hn : 16 ≤ Fintype.card ι) {k : ℝ} (hk : 0 < k) :
    U.loss (U.time k)/1000 ≤ U.deficit k ∧ 0 < U.loss (U.time k)/1000 :=
  Stacks.theorem_B1_1 Moment.weighted grad A h hn hk

/-- Theorem B1.2. The special case of a second factor on the line is
independent of the joint estimate, as proved in Domain.theorem_B1_2_line. -/
theorem theorem_B1_2 (grad : Moment.Gradient)
    {U A B : Domain} (hp : 2 ≤ A.dim) (hs : U.Splits A B) {k : ℝ} (hk : 0 < k) :
    let X := B.size * A.loss (U.time k)
    let Y := A.size * B.loss (U.time k)
    ((∀ u : ℝ, 0 < u → u ≤ k → 0 ≤ A.deficit u) → (X+Y)/17 ≤ U.deficit k) ∧
    ((∀ u : ℝ, 0 < u → u ≤ k → -A.meanDeficit 1 u / 2000 ≤ A.deficit u) →
      (X+Y)/24 ≤ U.deficit k) ∧
    (2 ≤ B.dim → max (X-15*Y) (Y-15*X) ≤ U.deficit k) :=
  Stacks.theorem_B1_2 Moment.weighted grad hp hs hk

/-- Theorem B1.3, under the directional translation and Euclidean
isoperimetric estimates. -/
theorem theorem_B1_3 (tr : Moment.Translation)
    (isop : ∀ d, 2 ≤ d → Iso.EuclideanIsoperimetry d)
    (A B : Domain) (hq : 2 ≤ B.dim) (e : Drum.Euc B.dim) (he : ‖e‖ = 1)
    (hf : B.sectionPerimeter e ≠ ⊤) :
    let P := (B.sectionPerimeter e).toReal
    (32 * P / B.size ≤ A.cheeger →
      ∀ U : Domain, U.Splits A B → ∀ k : ℝ, 0 < k →
        B.size/8 * A.loss (U.time k) ≤ U.deficit k ∧ 0 < B.size/8 * A.loss (U.time k)) ∧
    (∀ (a : ℝ) (ha : 0 < a), a ≤ A.iso * B.size / (32 * P) →
      ∀ U : Domain, U.Splits (Half.dilated A ha) B → ∀ k : ℝ, 0 < k →
        B.size/8 * (Half.dilated A ha).loss (U.time k) ≤ U.deficit k ∧
          0 < B.size/8 * (Half.dilated A ha).loss (U.time k)) :=
  Stacks.theorem_B1_3 (Moment.axis_from_translation tr) isop A B hq e he hf

end Stacks.Paper
