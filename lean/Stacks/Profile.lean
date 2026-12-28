-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.ProfileConvex
public import Stacks.Axes

@[expose] public section

noncomputable section
namespace Stacks.Profile

open Drum Set Stretch
variable {d : ℕ}

/-- Averaging the half-order weight over the ellipsoidal sections produces
a convex weight on the central section. The strict order-one comparison
therefore also handles a single long axis. -/
theorem elliptic_profile (F : Frame d) (hp : F.p = 1) {k : ℝ} (hk : 0 < k) :
    0 < F.profile (ball d) k := by
  have hd : 1 ≤ d - 1 := by have := F.hm; have := F.dim; omega
  obtain ⟨_, hphase, S, hs⟩ :=
    ellipse_integrals d (discrete hd) (scaling _) (positive_spectrum hd) F hp k hk
  have hg : ConvexWeight (elliptic k) :=
    ⟨elliptic_convex kernel_change hk, elliptic_cont k,
      fun _ _ => MeasureTheory.integral_nonneg fun _ => Real.sqrt_nonneg _,
      k^2, fun _ h => elliptic_support k h⟩
  obtain ⟨r, hr, hpos⟩ := elliptic_positive hk
  rw [F.profile_pos_iff (ball_smooth d).1 hk, hs, ← hphase]
  exact mul_lt_mul_of_pos_left
    (strict_convex F.hm F.center_domain S hg (hpos 0 ⟨le_rfl, hr⟩)) (c_pos 1)

/-- Strictness for all splittings of the ball. -/
theorem ball_profiles (d : ℕ) : PositiveProfiles (ball d) 1 := by
  apply one_or_many (ball_smooth d).1
  intro F hp k hk _
  exact elliptic_profile F hp hk

/-- Theorem A1.1 (4) for arbitrary intermediate semiaxes. -/
theorem theorem_A1_1_ellipsoids (hd : 2 ≤ d) (s : Slab d)
    (tr : LocalPatches d) (box : SplitBoxes d) : Main {ball d} 1 := by
  apply main_of_profiles s tr.traces box.limits (ball_smooth d).singleton le_rfl hd
  rintro V (rfl : V = ball d)
  exact ball_profiles d

/-- Corollary A8.1. In the bounded stretch case the limiting ellipsoid
has parallel ball sections, so the closed count in Theorem 1.1 suffices. -/
theorem theorem_A8_1 (hd : 3 ≤ d) (s : Slab d) (tr : LocalPatches d)
    (box : SplitBoxes d) (geo : BoundedImages d)
    (counting : Ellipsoid.BallSectionCounting d) : Stable d :=
  stable hd s tr.traces box.limits (ball_profiles d)
    (discrete (by omega)) (dilation (by omega)) geo (Axes.roundSections hd counting)

/-- The three-dimensional conclusion of Corollary A8.1 is uniform over
all invertible maps in the smooth neighborhood. -/
theorem theorem_A8_1_three (s : Slab 3) (tr : LocalPatches 3) (box : SplitBoxes 3)
    (geo : BoundedImages 3) (counting : Ellipsoid.BallSectionCounting 3) :
    ∃ (n : ℕ) (ε : ℝ), 0 < ε ∧ ∀ x : Test 3, Smooth x.U →
      Near (ball 3) x.U n → x.Gap ε :=
  (theorem_A8_1 le_rfl s tr box geo counting).three

end Stacks.Profile
end
