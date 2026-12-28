-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PolyPlanes
public import Stacks.PolySections

@[expose] public noncomputable section

open Drum Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace Stacks.Polytope

variable {d M : ℕ} {R : ℝ} {W : ℕ → Planes d M} {G : Planes d M}

structure Compact (W : ℕ → Planes d M) (G : Planes d M) (R : ℝ) : Prop where
  limit : Tendsto W atTop (𝓝 G)
  unit : ‖G‖ ≤ 1
  bounded : ∀ j, cell (W j) ⊆ Metric.ball 0 R

theorem extract (h : ∀ j, ‖W j‖ ≤ 1) (hb : ∀ j, cell (W j) ⊆ Metric.ball 0 R) :
    ∃ (φ : ℕ → ℕ) (G : Planes d M), StrictMono φ ∧ Compact (W ∘ φ) G R := by
  obtain ⟨G,hG,φ,hφ,hW⟩ := (isCompact_closedBall (0 : Planes d M) 1).tendsto_subseq
    (x := W) (fun j => by simpa [Metric.mem_closedBall] using h j)
  exact ⟨φ,G,hφ,hW,by simpa [Metric.mem_closedBall] using hG,fun j => hb _⟩

namespace Compact

variable (H : Compact W G R)
include H

theorem comp {φ : ℕ → ℕ} (hφ : StrictMono φ) : Compact (W ∘ φ) G R :=
  ⟨H.limit.comp hφ.tendsto_atTop,H.unit,fun j => H.bounded (φ j)⟩

theorem inner {z : ℕ → Euc d} {a : Euc d} (ha : a ∈ cell G)
    (ht : Tendsto z atTop (𝓝 a)) : ∀ᶠ j in atTop, z j ∈ cell (W j) := by
  apply eventually_all.mpr
  intro i
  have hi : Tendsto (fun j => W j i) atTop (𝓝 (G i)) := (tendsto_pi_nhds.mp H.limit) i
  exact (hi.inner ht).eventually_lt_const (ha i)

theorem outer {z : ℕ → Euc d} {a : Euc d} (ht : Tendsto z atTop (𝓝 a))
    (h : ∀ j, z j ∈ cell (W j)) : a ∈ closure (cell G) := by
  rw [cell_closure]
  intro i
  have hi : Tendsto (fun j => W j i) atTop (𝓝 (G i)) := (tendsto_pi_nhds.mp H.limit) i
  exact le_of_tendsto' (hi.inner ht) fun j => (h j i).le

theorem outside : cell G ⊆ Metric.ball 0 R := by
  intro a ha
  obtain ⟨j,hj⟩ := (H.inner ha tendsto_const_nhds).exists
  exact H.bounded j hj

theorem good : IsBoundedPosOpen (cell G) :=
  ⟨cell_open _,Metric.isBounded_ball.subset H.outside,
    (Metric.measure_ball_pos _ _ zero_lt_one).trans_le (measure_mono (cell_ball H.unit))⟩

theorem excluded {a : Euc d} (ha : a ∉ closure (cell G)) :
    ∀ᶠ j in atTop, a ∉ cell (W j) := by
  rw [cell_closure] at ha
  push Not at ha
  obtain ⟨i,hi⟩ := ha
  have ht : Tendsto (fun j => W j i) atTop (𝓝 (G i)) := (tendsto_pi_nhds.mp H.limit) i
  filter_upwards [(ht.inner (tendsto_const_nhds (x := a))).eventually_const_lt hi] with j hj h
  exact hj.not_ge (h i).le

theorem volumes : Tendsto (fun j => vol (cell (W j))) atTop (𝓝 (vol (cell G))) := by
  let e : Set (Euc d) → Euc d → ℝ := fun S => S.indicator (fun _ => (1:ℝ))
  have he : ∀ S, IsOpen S → (∫ z, e S z) = vol S :=
    fun _ h => integral_indicator_one h.measurableSet
  have hit : ∀ᵐ z, z ∉ frontier (cell G) := by
    rw [ae_iff]
    simpa only [not_not,ofPred_mem_eq] using (cell_convex G).addHaar_frontier volume
  have ht : ∀ᵐ z, Tendsto (fun j => e (cell (W j)) z) atTop (𝓝 (e (cell G) z)) := by
    filter_upwards [hit] with z hz
    apply tendsto_const_nhds.congr'
    by_cases h : z ∈ cell G
    · filter_upwards [H.inner h tendsto_const_nhds] with j hj
      simp [e,h,hj]
    have hx : z ∉ closure (cell G) := fun hc => hz ⟨hc, fun hi => h (interior_subset hi)⟩
    filter_upwards [H.excluded hx] with j hj
    simp [e,h,hj]
  have hI : Integrable (e (Metric.ball (0 : Euc d) R)) :=
    (integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr
      (integrableOn_const Metric.isBounded_ball.measure_lt_top.ne)
  have hi (j) : AEStronglyMeasurable (e (cell (W j))) volume :=
    (measurable_const.indicator (cell_open _).measurableSet).aestronglyMeasurable
  have hm (j) : ∀ᵐ z, ‖e (cell (W j)) z‖ ≤ e (Metric.ball (0 : Euc d) R) z := by
    refine Eventually.of_forall fun z => ?_
    by_cases hz : z ∈ cell (W j)
    · simp [e,hz,H.bounded j hz]
    simp only [e,indicator_of_notMem hz,norm_zero]
    exact indicator_nonneg (fun _ _ => zero_le_one) _
  have h := tendsto_integral_of_dominated_convergence _ hi hI hm ht
  simp_rw [fun j => he _ (cell_open (W j)),he _ (cell_open G)] at h
  exact h

end Compact
end Stacks.Polytope
