-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.StretchAxes
public import Stacks.StretchPatches
public import Stacks.StretchEllipsoid
public import Stacks.StretchRound

@[expose] public section

noncomputable section
namespace Stacks.Stretch

open Drum MeasureTheory Filter Set Topology
open scoped ContDiff ENNReal
open Classical

/-!
# Stretching and the second Weyl term

All results here are conditional reductions. The inputs to the all-frequency
theorems include the slab estimates, the local trace estimates in
`LocalPatches`, and the regular-fiber brackets in `SplitBoxes`. The two Weyl
results `joint` and `ellipsoid_weyl` can be used with `LocalPatches.traces`.
The separate spectral inputs concern the variational spectrum of `Drum`.
The normal graph convention and all target inequalities are in
`Stacks.StretchDefs`. The count argument in this namespace is frequency.
-/

variable {d : ℕ} {U : Domain d} {C : Family d}

/-- Only the transverse dimensions actually occurring with at least two
long axes need this package of spectral inputs. -/
def ManyInputs (d : ℕ) : Prop :=
  ∀ m p : ℕ, 0 < m → 2 ≤ p → m + p = d →
    Discrete m ∧ FourierInput m

/-- The interval count with addition over components. -/
def IntervalCount : Prop := ∀ W : Domain 1, IsBoundedPosOpen W → Polya W

/-- The convex planar instance of the cited Tang–Wang bound. -/
def PlanarCount : Prop := ∀ W : Domain 2, IsBoundedPosOpen W → Convex ℝ W → Polya W

theorem ManyInputs.positive (h : ManyInputs d) (hu : Smooth U) :
    PositiveProfiles U 2 := by
  intro F hp k hk hi
  obtain ⟨dis, fw⟩ := h _ _ F.hm hp F.dim
  apply F.positive_of_sections hu.1 hk hi
  exact Eventually.of_forall fun y hy => by
    simpa only [F.dim, Frame.density] using
      strict_many F.hm hp (F.fiber_domain hu.1 hy) hk dis fw (power_integral _ F.hp)

theorem one_or_many (h : ManyInputs d) (hu : Smooth U)
    (one : ∀ F : Frame d, F.p = 1 → ∀ k : ℝ, 0 < k →
      Integrable (F.density U k) → 0 < F.profile U k) : PositiveProfiles U 1 := by
  intro F hp k hk hi
  rcases hp.eq_or_lt with he | he
  · exact one F he.symm k hk hi
  · exact h.positive hu F he k hk hi

theorem count_profiles (h : ManyInputs d) (hu : Smooth U)
    (dis : Discrete (d-1)) (sp : PositiveSpectrum (d-1))
    (hc : ∀ F : Frame d, F.p = 1 → ∀ y, (F.fiber U y).Nonempty → Polya (F.fiber U y)) :
    PositiveProfiles U 1 := by
  apply one_or_many h hu
  intro F hp k hk hi
  have hm : F.m = d - 1 := by have := F.dim; omega
  have he : F.m + 1 = d := by have := F.dim; omega
  apply F.positive_of_sections hu.1 hk hi
  apply Eventually.of_forall
  intro y hy
  unfold Frame.density
  rw [hp]
  simpa only [he] using strict_half (F.fiber_domain hu.1 hy)
    (by rw [hm]; exact dis) (by rw [hm]; exact sp) (slice_constant F.hm) (hc F hp y hy) hk

theorem ball_profiles (h : ManyInputs d) (fw : FourierInput (d-1))
    (ds : Discrete (d-1)) (scale : EigenScaling (d-1)) (sp : PositiveSpectrum (d-1)) :
    PositiveProfiles (ball d) 1 := by
  apply one_or_many h (ball_smooth d)
  intro F hp k hk _
  have hm : F.m = d - 1 := by have := F.dim; omega
  exact elliptic_profile kernel_change (ellipse_integrals d ds scale sp) F hp (by rw [hm]; exact fw) hk

/-- A1.1 (1). -/
theorem two_long (hd : 3 ≤ d) (hc : CompactFamily C)
    (s : Slab d) (tr : LocalPatches d) (box : SplitBoxes d) (h : ManyInputs d) :
    Main C 2 :=
  main_of_profiles s tr.traces box.limits hc (by decide) hd fun _ hu => h.positive (hc.2.1 _ hu)

/-- A1.1 (2). -/
theorem convex_three {C : Family 3} (hc : CompactFamily C) (cv : ConvexFamily C)
    (s : Slab 3) (tr : LocalPatches 3) (box : SplitBoxes 3) (h : ManyInputs 3)
    (dis : Discrete 2) (sp : PositiveSpectrum 2) (tw : PlanarCount) :
    Main C 1 := by
  apply main_of_profiles s tr.traces box.limits hc le_rfl (by decide)
  intro V hv
  have hu := hc.2.1 _ hv
  refine count_profiles h hu dis sp ?_
  intro F hp y hy
  have hm : F.m = 2 := by have := F.dim; omega
  have ha : ∀ W : Domain F.m, IsBoundedPosOpen W → Convex ℝ W → Polya W := by
    rw [hm]; exact tw
  exact ha _ (F.fiber_domain hu.1 hy) (F.fiber_convex (cv _ hv) y)

/-- A1.1 (3). -/
theorem planar {C : Family 2} (hc : CompactFamily C)
    (s : Slab 2) (tr : LocalPatches 2) (box : SplitBoxes 2)
    (dis : Discrete 1) (sp : PositiveSpectrum 1) (ic : IntervalCount) :
    Main C 1 := by
  apply main_of_profiles s tr.traces box.limits hc le_rfl (by decide)
  intro V hv
  have hu := hc.2.1 _ hv
  have h : ManyInputs 2 := by intro m p hm hp he; omega
  refine count_profiles h hu dis sp ?_
  intro F hp y hy
  have hm : F.m = 1 := by have := F.dim; omega
  have ha : ∀ W : Domain F.m, IsBoundedPosOpen W → Polya W := by rw [hm]; exact ic
  exact ha _ (F.fiber_domain hu.1 hy)

/-- A1.1 (4). No restriction on intermediate semiaxes. -/
theorem ellipsoids (hd : 2 ≤ d) (s : Slab d) (tr : LocalPatches d) (box : SplitBoxes d)
    (h : ManyInputs d) (fw : FourierInput (d-1))
    (ds : Discrete (d-1)) (scale : EigenScaling (d-1)) (sp : PositiveSpectrum (d-1)) :
    Main {ball d} 1 := by
  apply main_of_profiles s tr.traces box.limits (ball_smooth d).singleton le_rfl hd
  rintro V (rfl : V = ball d)
  exact ball_profiles h fw ds scale sp

theorem HalfOrder.uniform (ho : HalfOrder d) (hd : 2 ≤ d) (s : Slab d)
    (tr : LocalPatches d) (box : SplitBoxes d) (h : ManyInputs d) (hf : Faces d)
    (dis : Discrete (d-1)) : UniformConvex d := by
  intro C hc cv
  apply main_of_profiles s tr.traces box.limits hc le_rfl hd
  intro V hv
  have hu := hc.2.1 _ hv
  exact one_or_many h hu fun F hp _ hk hi =>
    ho.positive hf dis hu (cv _ hv) F hp hk hi

/-- A1.4. The three implications are available separately to avoid
requiring the inputs for the reverse direction when using the forward one. -/
theorem half_order_equivalence (hd : 2 ≤ d) (s : Slab d)
    (tr : LocalPatches d) (box : SplitBoxes d) (h : ManyInputs d) (hf : Faces d)
    (dis : Discrete (d-1)) (P : Products d) :
    (HalfOrder d ↔ FixedConvex d) ∧ (FixedConvex d ↔ UniformConvex d) := by
  have a : HalfOrder d → UniformConvex d := fun ho => ho.uniform hd s tr box h hf dis
  have b : FixedConvex d → HalfOrder d := fun ht => ht.half hd P dis
  exact ⟨⟨fun ho => (a ho).fixed, b⟩, ⟨fun ht => a (b ht), UniformConvex.fixed⟩⟩

/-- A8.1 with the profile hypothesis discharged. -/
theorem ball_stability (hd : 3 ≤ d) (s : Slab d) (tr : LocalPatches d) (box : SplitBoxes d)
    (h : ManyInputs d) (fw : FourierInput (d-1))
    (ds : Discrete (d-1)) (scale : EigenScaling (d-1)) (sp : PositiveSpectrum (d-1))
    (dis : Discrete d) (dil : DilationComparison d) (geo : BoundedImages d)
    (pa : PrincipalAxes d) (pb : ParallelBallBound d) : Stable d :=
  stable hd s tr.traces box.limits (ball_profiles h fw ds scale sp) dis dil geo (round_sections pa pb)

end Stacks.Stretch
end
