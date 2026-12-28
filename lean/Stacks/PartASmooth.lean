-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.SmoothClaims
public import Stacks.MicroAnalysis
public import Stacks.SardSurface

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology


open Drum
namespace Stacks.Paper
open Stretch Short Micro

variable {d : ℕ} {C : Family d}

/-- A1.1(i). At least two long directions, no convexity assumption. -/
theorem A1_1_two_long (oneTerm : LocalDirichlet d) (clusters : LocalSlices d)
    (riesz : FrozenLaw d) (trace : GraphTrace d) (measures : DirichletMeasures d)
    (paths : Propagates d)
    (hd : 3 ≤ d) (hc : CompactFamily C) : Main C 2 :=
  SmoothPart.two_long sard_surface (dirichlet_models (by omega) oneTerm clusters riesz trace measures paths) hd hc

/-- A1.1(ii). In dimension three the transverse count uses the planar
Dirichlet inequality of Tang and Wang. -/
theorem A1_1_convex (oneTerm : LocalDirichlet 3) (clusters : LocalSlices 3)
    (riesz : FrozenLaw 3) (trace : GraphTrace 3) (measures : DirichletMeasures 3)
    (paths : Propagates 3)
    (tw : PlanarCount) {C : Family 3} (hc : CompactFamily C) (cv : ConvexFamily C) : Main C 1 :=
  SmoothPart.convex sard_surface (dirichlet_models (by decide) oneTerm clusters riesz trace measures paths) hc cv tw

/-- A1.1(iii). Compact smooth planar families, possibly disconnected. -/
theorem A1_1_planar (oneTerm : LocalDirichlet 2) (clusters : LocalSlices 2)
    (riesz : FrozenLaw 2) (trace : GraphTrace 2) (measures : DirichletMeasures 2)
    (paths : Propagates 2)
    {C : Family 2} (hc : CompactFamily C) : Main C 1 :=
  SmoothPart.planar sard_surface (dirichlet_models le_rfl oneTerm clusters riesz trace measures paths) hc

/-- A1.1(iv). The unit ball under invertible linear maps whose largest to smallest singular value ratio is sufficiently large. -/
theorem A1_1_ball (oneTerm : LocalDirichlet d) (clusters : LocalSlices d)
    (riesz : FrozenLaw d) (trace : GraphTrace d) (measures : DirichletMeasures d)
    (paths : Propagates d)
    (hd : 2 ≤ d) : Main {ball d} 1 :=
  SmoothPart.ellipsoids sard_surface (dirichlet_models hd oneTerm clusters riesz trace measures paths) hd

/-- A1.2. The two limits have no relative rate condition. -/
theorem A1_2 (oneTerm : LocalDirichlet d) (clusters : LocalSlices d)
    (riesz : FrozenLaw d) (trace : GraphTrace d) (measures : DirichletMeasures d)
    (paths : Propagates d)
    (hd : 2 ≤ d) (hc : CompactFamily C) : Joint C :=
  SmoothPart.joint sard_surface (dirichlet_models hd oneTerm clusters riesz trace measures paths) hc

/-- A1.3, including arbitrary translations. -/
theorem A1_3 (oneTerm : LocalDirichlet d) (clusters : LocalSlices d)
    (riesz : FrozenLaw d) (trace : GraphTrace d) (measures : DirichletMeasures d)
    (paths : Propagates d) (hd : 2 ≤ d) :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ x : Test d, x.U = ball d → x.short = 1 →
      K ≤ x.k → ∀ z : Euc d,
      let S := translateSet x.D z
      |count S x.k - c d * vol S * x.k ^ d +
        c (d-1)/4 * area S * x.k ^ (d-1)| ≤ ε * (vol S * x.k ^ (d-1)) :=
  SmoothPart.translated sard_surface (dirichlet_models hd oneTerm clusters riesz trace measures paths)

/-- A1.4. Equivalence with the non-strict half-order inequality. -/
theorem A1_4 (oneTerm : LocalDirichlet d) (clusters : LocalSlices d)
    (riesz : FrozenLaw d) (trace : GraphTrace d) (measures : DirichletMeasures d)
    (paths : Propagates d)
    (hd : 2 ≤ d) : (HalfOrder d ↔ FixedConvex d) ∧ (FixedConvex d ↔ UniformConvex d) :=
  SmoothPart.half_order sard_surface (dirichlet_models hd oneTerm clusters riesz trace measures paths) hd

/-- A8.1. The proof of the section theorem is internal. -/
theorem A8_1 (oneTerm : LocalDirichlet d) (clusters : LocalSlices d)
    (riesz : FrozenLaw d) (trace : GraphTrace d) (measures : DirichletMeasures d)
    (paths : Propagates d) (hd : 3 ≤ d) : Stable d :=
  SmoothPart.stability sard_surface (dirichlet_models (by omega) oneTerm clusters riesz trace measures paths) hd

open Infimum

/-- A5.1. The limiting infimum is over the section profiles. -/
theorem A5_1 (oneTerm : LocalDirichlet d) (clusters : LocalSlices d)
    (riesz : FrozenLaw d) (trace : GraphTrace d) (measures : DirichletMeasures d)
    (paths : Propagates d)
    {q : ℕ} (hc : CompactFamily C) (hq : 1 ≤ q) (hd : q < d) :
    (profiles C q).Nonempty ∧ BddBelow (profiles C q) ∧
    (∀ᶠ L in atTop, (deficits C q L).Nonempty ∧ BddBelow (deficits C q L)) ∧
    Tendsto (fun L : ℝ => sInf (deficits C q L)) atTop (𝓝 (sInf (profiles C q))) ∧
    ((∀ U ∈ C, ∀ F : Frame d, q ≤ F.p → ∀ k : ℝ, 0 < k → 0 < F.profile U k) →
      0 < sInf (profiles C q)) :=
  SmoothPart.infimum sard_surface (dirichlet_models (by omega) oneTerm clusters riesz trace measures paths) hc hq hd

end Stacks.Paper
