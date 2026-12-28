-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PacketFocus
public import Stacks.PacketDouble

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.FreeWave Stacks.Edges Stacks.Patch.Spectrum
open scoped RealInnerProductSpace FourierTransform
namespace Stacks.Packets
variable {d : ℕ} {D : Set (Euc d)} {k : ℝ} (S : Patch.Spectrum D k)
    {v : Euc d → ℝ} {f : ℝ → ℝ} {a : ℝ}
open Band
variable {w : Euc d} {q s : ℝ}
open Stacks.Polytope Metric
variable {ω : Direction d} {g : ℝ → ℝ} {b : ℝ}

variable {M : ℕ} {P : ℕ → Body d M} {Q : ℕ → ℝ} {c : Euc d} {δ A : ℝ}

variable {V : ℕ → Euc d → ℝ} {r : ℕ → ℝ}

variable (T : ∀ j, Patch.Spectrum (P j).region (Q j))


def angularLoss (v : Euc d → ℝ) (f : ℝ → ℝ) (q : ℝ) (ω : Direction d) :=
  bundle S v f q ω - ∫ s, f s

def Resolved {U : ℕ → Set (Euc d)} (T : ∀ j, Patch.Spectrum (U j) (Q j))
    (c : Euc d) (f : ℝ → ℝ) (V : ℕ → Euc d → ℝ) :=
  ∀ᵐ ω : Direction d ∂(volume : Measure (Euc d)).toSphere,
    ∀ᶠ n in atTop, Tendsto (fun j => bundle (T j) (spot c (V n)) f (Q j) ω)
      atTop (𝓝 (∫ s, f s))

set_option maxHeartbeats 600000 in
theorem Resolved.angular {U : ℕ → Set (Euc d)} (T : ∀ j, Patch.Spectrum (U j) (Q j))
    (H : Resolved T c f V)
    (ho : ∃ A : ℝ, 0 < A ∧ ∀ᶠ j in atTop, closedBall c (A+Real.sqrt d*A) ⊆ U j)
    (hf : Shortenable f a) (hV : Focus r V) (hQ : Tendsto Q atTop atTop) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ᶠ j in atTop,
      (∫ ω, |angularLoss (T j) (spot c (V n)) f (Q j) ω|
        ∂(volume : Measure (Euc d)).toSphere) ≤ ε := by
  obtain ⟨A,hA,hd⟩ := ho
  obtain ⟨g,b,hg,ha⟩ := hf A hA
  let L := fun n j => angularLoss (T j) (spot c (V n)) f (Q j)
  let σ := (volume : Measure (Euc d)).toSphere
  have hr := hV.small.eventually (gt_mem_nhds hA)
  have he (n) (hn : r n < A) : ∀ᶠ j in atTop,
      closedBall c (r n + Real.sqrt d*A) ⊆ U j :=
    hd.mono fun j hj => (closedBall_subset_closedBall (by linarith)).trans hj
  have hu n := spot_test c (hV.test n)
  have hs n := spot_support c (hV.support n)
  have hc : ∀ᶠ n in atTop, ∃ C : ℝ, ∀ᶠ j in atTop, AEStronglyMeasurable (L n j) σ ∧
      ∀ᵐ ω ∂σ, |L n j ω| ≤ C := by
    filter_upwards [hr] with n hn
    obtain ⟨B,hB⟩ := dir_bound (f := f) (hu n) hg.bound
    refine ⟨B+|∫ s, f s|,?_⟩
    filter_upwards [he n hn,hQ.eventually (eventually_ge_atTop 1)] with j hj hq
    have hm := (bundle_trace (T j) (hu n) hg.test (zero_lt_one.trans_le hq)).1
    refine ⟨hm.1.sub aestronglyMeasurable_const,.of_forall fun ω => ?_⟩
    exact (abs_sub _ _).trans (add_le_add_left
      (hB (T j) (Q j) hq (hg.dominates (T j) (hu n) (hs n) hj ha _) ω) _)
  refine double_limit (μ := σ) (F := L) hc (A := 2*((∫ s, g s)+1)+|∫ s, f s|) ?_ ?_
  · filter_upwards [hr] with n hn
    refine .of_forall fun ω => ?_
    have hl := hg.bound_limit T (hu n) (hs n) ha (he n hn) hQ ω
    rw [hV.mass,one_mul] at hl
    filter_upwards [he n hn,hQ.eventually (eventually_ge_atTop 1),
      hl.eventually (gt_mem_nhds (lt_add_one _))] with j hj hq hh
    have hu' := hg.bundle_le (T j) (hu n) (hs n) hj ha hq ω
    exact (abs_sub _ _).trans (add_le_add_left (hu'.trans
      (mul_le_mul_of_nonneg_left hh.le zero_le_two)) _)
  filter_upwards [H] with ω hω
  intro ε hε
  filter_upwards [hω] with n hl
  filter_upwards [Metric.tendsto_nhds.mp hl ε hε] with j hj
  exact (Real.dist_eq ..).symm.le.trans hj.le

theorem Inside.angular (H : Inside P c a) (hf : Shortenable f a)
    (hV : Focus r V) (hQ : Tendsto Q atTop atTop) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ᶠ j in atTop,
      (∫ ω, |angularLoss (T j) (spot c (V n)) f (Q j) ω|
        ∂(volume : Measure (Euc d)).toSphere) ≤ ε := by
  refine Resolved.angular T ?_ H.openBall hf hV hQ
  obtain ⟨A,hA,hd⟩ := H.openBall
  obtain ⟨g,b,hg,ha⟩ := hf A hA
  have hr := hV.small.eventually (gt_mem_nhds hA)
  have he (n) (hn : r n < A) : ∀ᶠ j in atTop,
      closedBall c (r n + Real.sqrt d*A) ⊆ (P j).region :=
    hd.mono fun j hj => (closedBall_subset_closedBall (by linarith)).trans hj
  filter_upwards [H.paths] with ω hω
  obtain ⟨ρ,hρ⟩ := hω
  filter_upwards [hr,hV.small.eventually (gt_mem_nhds hρ.radius)] with n hn hm
  have hl := (hρ.smaller (hV.pos n) hm.le).bundle_limit T (ω := ω)
    hg (hV.test n) (hV.support n) ha (he n hn) hQ
  rw [hV.norm,one_mul] at hl
  exact hl

end Stacks.Packets
