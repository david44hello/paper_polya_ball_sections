-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.SmoothOffset

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Packets Stacks.Edges Metric
open scoped ContDiff ENNReal
namespace Stacks.Short
variable {d : ℕ} {σ : ℝ} {P : ℕ → Problem d σ}

namespace Convergence
variable (H : Convergence P)
variable {φ : ℕ → ℕ} {y : Euc d} {b : ℝ}

/-- Fill the unused indices of a subsequence with its limit. -/
theorem extend_subseq {X : Type*} [TopologicalSpace X] (hφ : StrictMono φ)
    {w : ℕ → X} {z : X} (hw : Tendsto w atTop (𝓝 z)) :
    ∃ u : ℕ → X, Tendsto u atTop (𝓝 z) ∧ ∀ j, u (φ j) = w j := by
  classical
  let u := Function.extend φ w (fun _ => z)
  have he (j : ℕ) : u (φ j) = w j := hφ.injective.extend_apply _ _ _
  refine ⟨u,?_,he⟩
  intro s hs
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hw.eventually (eventually_mem_set.mpr hs))
  change ∀ᶠ i in atTop, u i ∈ s
  refine eventually_atTop.mpr ⟨φ N,fun i hi => ?_⟩
  by_cases h : ∃ j, φ j = i
  · obtain ⟨j,rfl⟩ := h
    rw [he]
    exact hN j (hφ.le_iff_le.mp hi)
  · simpa [u,Function.extend,h] using mem_of_mem_nhds hs

/-- The chart jets along a subsequence at arbitrary converging points. -/
theorem jets_subseq (hφ : StrictMono φ) {w : ℕ → Euc d} {z : Euc d}
    (hw : Tendsto w atTop (𝓝 z)) (n : ℕ) :
    Jets.Through n w z (H.view ∘ φ) (fun u => H.a + H.T u) := by
  obtain ⟨u,hu,he⟩ := extend_subseq hφ hw
  intro i hi
  simpa only [Function.comp_def,he] using (H.jets u z hu n i hi).comp hφ.tendsto_atTop

variable {x : ℕ → Euc d} {c : Euc d}

/-- All derivatives of the charts at the points corresponding to `x j` in length units. -/
theorem view_jets (hφ : StrictMono φ) (hy : Tendsto (H.offset ∘ φ) atTop (𝓝 y))
    (hr : Tendsto (H.ratio ∘ φ) atTop (𝓝 b)) (hx : Tendsto x atTop (𝓝 c)) (n : ℕ) :
    Jets.Through n (fun j => H.offset (φ j) + H.ratio (φ j) • x j) (y + b • c)
      (H.view ∘ φ) (fun u => H.a + H.T u) :=
  H.jets_subseq hφ (hy.add (hr.smul hx)) n

theorem view_tendsto (hφ : StrictMono φ) (hy : Tendsto (H.offset ∘ φ) atTop (𝓝 y))
    (hr : Tendsto (H.ratio ∘ φ) atTop (𝓝 b)) (hx : Tendsto x atTop (𝓝 c)) :
    Tendsto (fun j => H.view (φ j) (H.offset (φ j) + H.ratio (φ j) • x j))
      atTop (𝓝 (H.a + H.T (y + b • c))) :=
  (H.view_jets hφ hy hr hx 0).value

/-- Derivatives with respect to the length-unit coordinates also converge. -/
theorem recentered_jets (hφ : StrictMono φ) (hy : Tendsto (H.offset ∘ φ) atTop (𝓝 y))
    (hr : Tendsto (H.ratio ∘ φ) atTop (𝓝 b)) (hx : Tendsto x atTop (𝓝 c)) (n : ℕ) :
    Jets.Through n x c
      (fun j u => H.view (φ j) (H.offset (φ j) + H.ratio (φ j) • u))
      (fun u => H.a + H.T (y + b • u)) := by
  have hl := hr.smul (tendsto_const_nhds (x := ContinuousLinearMap.id ℝ (Euc d)))
  have ha := Jets.affine hy hl hx n
  exact (H.view_jets hφ hy hr hx n).comp (z := x) (a := c)
    (f := fun j u => H.offset (φ j) + H.ratio (φ j) • u) (g := fun u => y + b • u) ha
    (fun _ => by fun_prop) (by fun_prop)
    (fun j _ => (H.charts (φ j)).contDiffAt) (fun _ => (contDiff_const.add H.T.contDiff).contDiffAt)

theorem view_mem_iff (j : ℕ) (u : Euc d) :
    H.view j (H.offset j + H.ratio j • u) ∈ H.V ↔ u ∈ (P j).domainInUnits := by
  rw [H.inside,H.recenter,Problem.domainInUnits,mem_preimage]

private theorem eventually_same_side {X : Type*} [TopologicalSpace X] {s : Set X} {z : X}
    (hz : z ∉ frontier s) : ∀ᶠ u in 𝓝 z, u ∈ s ↔ z ∈ s := by
  by_cases h : z ∈ closure s
  · have hi : z ∈ interior s := by_contra fun hn => hz ⟨h,hn⟩
    filter_upwards [mem_interior_iff_mem_nhds.mp hi] with u hu
    exact iff_of_true hu (interior_subset hi)
  · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h] with u hu
    exact iff_of_false (fun ha => hu (subset_closure ha)) (fun ha => h (subset_closure ha))

/-- A condition that eventually holds along every sequence tending to the center
holds on a fixed closed ball for all sufficiently large indices. -/
theorem eventually_closedBall_of_seq {X : Type*} [PseudoMetricSpace X] {z : X}
    {p : ℕ → X → Prop} (h : ∀ w : ℕ → X, Tendsto w atTop (𝓝 z) → ∀ᶠ j in atTop, p j (w j)) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ j in atTop, ∀ u ∈ closedBall z r, p j u := by
  by_contra hn
  have bad (n : ℕ) : ∃ j ≥ n, ∃ u ∈ closedBall z (1 / ((n : ℝ) + 1)), ¬ p j u := by
    by_contra! h'
    exact hn ⟨1 / ((n : ℝ) + 1),by positivity,eventually_atTop.mpr ⟨n,h'⟩⟩
  choose j hj w hw hp using bad
  have ht : Tendsto j atTop atTop := tendsto_atTop_mono hj tendsto_id
  have hwz : Tendsto w atTop (𝓝 z) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => mem_closedBall.mp (hw n))
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨ψ,hψ,hjψ⟩ := strictMono_subseq_of_tendsto_atTop ht
  obtain ⟨u,hu,he⟩ := extend_subseq hjψ (hwz.comp hψ.tendsto_atTop)
  obtain ⟨i,hi⟩ := (hjψ.tendsto_atTop.eventually (h u hu)).exists
  rw [he] at hi
  exact hp (ψ i) hi

/-- Away from the limiting frontier, an entire closed ball in length units
eventually lies on the same side as the limiting image of its center. -/
theorem local_sides (hφ : StrictMono φ) (_hb : 0 < b)
    (hy : Tendsto (H.offset ∘ φ) atTop (𝓝 y)) (hr : Tendsto (H.ratio ∘ φ) atTop (𝓝 b))
    (c : Euc d) (hc : H.a + H.T (y + b • c) ∉ frontier H.V) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ j in atTop, ∀ x ∈ closedBall c r,
      x ∈ (P (φ j)).domainInUnits ↔ H.a + H.T (y + b • c) ∈ H.V := by
  apply eventually_closedBall_of_seq
  intro w hw
  have ht := H.view_tendsto hφ hy hr hw
  filter_upwards [ht.eventually (eventually_same_side hc)] with j hj
  exact (H.view_mem_iff (φ j) (w j)).symm.trans hj

end Convergence
end Stacks.Short
