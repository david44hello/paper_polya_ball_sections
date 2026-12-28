-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.BoxProof
public import Stacks.First
public import Stacks.Center
public import Stacks.SplitEndpoints
public import Stacks.Infimum
public import Stacks.SplitAbel

@[expose] public noncomputable section
open Drum Set MeasureTheory Filter Topology
namespace Stacks.Paper.SmoothPart
open Stretch

variable {d : ℕ} {C : Family d}

/-- Lemma A4.1 applied to the prescribed finite frame. -/
theorem ray (s : Sard d) {U : Stretch.Domain d} (hu : Smooth U) (F : Frame d)
    {k : ℝ} (hk : 0 < k) :
    Tendsto (fun n => (Infimum.ray F hu.1 hk n).deficit) atTop (𝓝 (F.profile U k)) :=
  Splitting.exact_ray (Boxes.comparisons s) hu F hk

/-- The four assertions in A1.1 after the bounded-frequency argument. -/
theorem two_long (s : Sard d) (w : ModelEstimates d) (hd : 3 ≤ d) (hc : CompactFamily C) :
    Main C 2 :=
  theorem_A1_1_two_long hd hc (w.patches s) (Boxes.comparisons s)

theorem convex (s : Sard 3) (w : ModelEstimates 3) {C : Family 3}
    (hc : CompactFamily C) (cv : ConvexFamily C) (tw : PlanarCount) : Main C 1 :=
  theorem_A1_1_convex hc cv (w.patches s) (Boxes.comparisons s) tw

theorem planar (s : Sard 2) (w : ModelEstimates 2) {C : Family 2}
    (hc : CompactFamily C) : Main C 1 :=
  theorem_A1_1_planar hc (w.patches s) (Boxes.comparisons s)

theorem ellipsoids (s : Sard d) (w : ModelEstimates d) (hd : 2 ≤ d) : Main {ball d} 1 :=
  theorem_A1_1_ball hd (w.patches s) (Boxes.comparisons s)

theorem joint (s : Sard d) (w : ModelEstimates d) (hc : CompactFamily C) : Joint C :=
  theorem_A1_2 hc (w.patches s)

theorem translated (s : Sard d) (w : ModelEstimates d) :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ x : Test d, x.U = ball d → x.short = 1 →
      K ≤ x.k → ∀ z : Euc d,
      let S := translateSet x.D z
      |count S x.k - c d * vol S * x.k ^ d +
        c (d-1)/4 * area S * x.k ^ (d-1)| ≤ ε * (vol S * x.k ^ (d-1)) :=
  theorem_A1_3 (w.patches s)

theorem half_order (s : Sard d) (w : ModelEstimates d) (hd : 2 ≤ d) :
    (HalfOrder d ↔ FixedConvex d) ∧ (FixedConvex d ↔ UniformConvex d) :=
  theorem_A1_4 hd (w.patches s) (Boxes.comparisons s)

theorem stability (s : Sard d) (w : ModelEstimates d) (hd : 3 ≤ d) : Stable d :=
  Paper.stable hd (w.patches s) (Boxes.comparisons s)

open Infimum

theorem infimum (s : Sard d) (w : ModelEstimates d) {q : ℕ} (hc : CompactFamily C)
    (hq : 1 ≤ q) (hd : q < d) :
    (profiles C q).Nonempty ∧ BddBelow (profiles C q) ∧
    (∀ᶠ L in atTop, (deficits C q L).Nonempty ∧ BddBelow (deficits C q L)) ∧
    Tendsto (fun L : ℝ => sInf (deficits C q L)) atTop (𝓝 (sInf (profiles C q))) ∧
    ((∀ U ∈ C, ∀ F : Frame d, q ≤ F.p → ∀ k : ℝ, 0 < k → 0 < F.profile U k) →
      0 < sInf (profiles C q)) :=
  proposition_A5_1 (w.patches s) (Boxes.split s) hc hq hd

end Stacks.Paper.SmoothPart
