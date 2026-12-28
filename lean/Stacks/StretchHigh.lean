-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.StretchDefs

@[expose] public section

noncomputable section
namespace Stacks.Stretch

open Drum MeasureTheory Filter Set Topology
open scoped ContDiff ENNReal
open Classical

variable {d : ℕ}

/-- Smooth convergence of the inputs before applying the maps. -/
structure Limit (x : ℕ → Test d) (V : Domain d) : Prop where
  smooth : Smooth V
  members : ∀ j, Smooth (x j).U
  conv : Converges (fun j => (x j).U) V

theorem Limit.comp {x : ℕ → Test d} {V : Domain d} (h : Limit x V)
    {φ : ℕ → ℕ} (hp : StrictMono φ) : Limit (x ∘ φ) V :=
  ⟨h.smooth, fun _ => h.members _, h.conv.comp hp.tendsto_atTop⟩

theorem extract_limit {C : Family d} (hc : CompactFamily C) {x : ℕ → Test d}
    (hx : ∀ j, (x j).U ∈ C) :
    ∃ V ∈ C, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Limit (x ∘ φ) V := by
  obtain ⟨V, hv, φ, hφ, h⟩ := hc.2.2 _ hx
  exact ⟨V, hv, φ, hφ, hc.2.1 _ hv, fun j => hc.2.1 _ (hx _), h⟩

/-- A split into escaping sequences and finite subsequential limits, including zero. -/
theorem split_limit (f : ℕ → ℝ) (h : ∀ j, 0 ≤ f j) :
    Tendsto f atTop atTop ∨
      ∃ k : ℝ, 0 ≤ k ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (f ∘ φ) atTop (𝓝 k) := by
  refine or_iff_not_imp_left.mpr fun hn => ?_
  rw [tendsto_atTop, not_forall] at hn
  obtain ⟨M, hm⟩ := hn
  have hb : ∃ᶠ j in atTop, f j ∈ Icc 0 M :=
    (not_eventually.mp hm).mono fun j hj => ⟨h j, (not_le.mp hj).le⟩
  obtain ⟨k, hk, φ, hφ, ht⟩ := tendsto_subseq_of_frequently_bounded isCompact_Icc.isBounded hb
  rw [isClosed_Icc.closure_eq] at hk
  exact ⟨k, hk.1, φ, hφ, ht⟩

/-- Normalized local trace discrepancies with the discarded patches separated out.
The cost of the exceptional patches is first made small by the choice of scale
and critical-value neighborhood. The retained weights may depend on that choice. -/
structure Cover (x : ℕ → Test d) where
  n : ℕ → ℕ
  term : (j : ℕ) → Fin (n j) → ℝ
  total : ∀ j, (x j).err = ∑ i, term j i
  bounds : ∀ δ : ℝ, 0 < δ →
    ∃ (M : ℝ) (bad good : (j : ℕ) → Fin (n j) → ℝ), 0 < M ∧
      (∀ᶠ j in atTop, (∑ i, bad j i) ≤ δ ∧ (∑ i, good j i) ≤ M) ∧
      ∀ η : ℝ, 0 < η → ∀ᶠ j in atTop, ∀ i, |term j i| ≤ bad j i + η * good j i

theorem Cover.vanish {x : ℕ → Test d} (a : Cover x) :
    Tendsto (fun j => (x j).err) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨M, bad, good, hm, hb, hg⟩ := a.bounds (ε / 3) (by positivity)
  filter_upwards [hb, hg (ε / 3 / M) (by positivity)] with j hj hi
  rw [Real.dist_eq, sub_zero, a.total]
  calc
    _ ≤ ∑ i, |a.term j i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, (bad j i + ε / 3 / M * good j i) := Finset.sum_le_sum fun i _ => hi i
    _ = (∑ i, bad j i) + ε / 3 / M * ∑ i, good j i := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ ε / 3 + ε / 3 / M * M := add_le_add hj.1 (mul_le_mul_of_nonneg_left hj.2 (by positivity))
    _ < ε := by rw [div_mul_cancel₀ _ hm.ne']; linarith

/-- Outstanding high-frequency input: existence of the local trace partitions
and their estimates along a subsequence, also for perturbations of a ball.
Frequencies and errors are measured in shortest-axis units. -/
def LocalTraces (d : ℕ) : Prop :=
  ∀ (x : ℕ → Test d) (V : Domain d), Limit x V →
    Tendsto (fun j => (x j).freq) atTop atTop →
    (Tendsto (fun j => (x j).ratio 1) atTop atTop ∨ V = ball d) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Nonempty (Cover (x ∘ φ))

theorem LocalTraces.vanish {x : ℕ → Test d} {V : Domain d} (tr : LocalTraces d)
    (h : Limit x V) (hk : Tendsto (fun j => (x j).freq) atTop atTop)
    (ha : Tendsto (fun j => (x j).ratio 1) atTop atTop ∨ V = ball d) :
    Tendsto (fun j => (x j).err) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  by_contra hn
  obtain ⟨φ, hφ, hp⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
  obtain ⟨ψ, hψ, ⟨a⟩⟩ := tr _ _ (h.comp hφ) (hk.comp hφ.tendsto_atTop)
    (ha.imp_left fun t => t.comp hφ.tendsto_atTop)
  obtain ⟨j, hj⟩ := (Metric.tendsto_nhds.mp a.vanish ε he).exists
  exact hp (ψ j) hj

theorem normalized_err (x : Test d) (hs : x.short = 1) (ε : ℝ) :
    |x.remainder| ≤ ε * (vol x.D * x.k ^ (d - 1)) ↔ |x.err| ≤ ε := by
  have hv : 0 < vol x.D * x.k ^ (d - 1) := mul_pos (vol_pos x.domain) (pow_pos x.hk _)
  rw [Test.err, hs, div_one, abs_div, abs_of_pos hv, div_le_iff₀ hv]

/-- Uniformization on a compact family, allowing the nonescaping case
precisely when the limit is the ball. -/
theorem uniform_weyl (tr : LocalTraces d) {C : Family d} (hc : CompactFamily C)
    (ε : ℝ) (he : 0 < ε) :
    ∃ K : ℝ, ∀ x : Test d, x.U ∈ C → K ≤ x.freq →
      (K ≤ x.ratio 1 ∨ x.U = ball d) → |x.err| ≤ ε := by
  by_contra! hn
  choose x hx hk ha hb using fun n : ℕ => hn n
  obtain ⟨V, _, φ, hφ, hv⟩ := extract_limit hc hx
  have ht := tendsto_atTop_mono hk (tendsto_natCast_atTop_atTop (R := ℝ))
  by_cases hr : Tendsto (fun j => (x (φ j)).ratio 1) atTop atTop
  · obtain ⟨j, hj⟩ := (Metric.tendsto_nhds.mp
      (tr.vanish hv (ht.comp hφ.tendsto_atTop) (.inl hr)) ε he).exists
    rw [Real.dist_eq, sub_zero] at hj
    exact (hb _).not_ge hj.le
  · rw [tendsto_atTop, not_forall] at hr
    obtain ⟨M, hM⟩ := hr
    obtain ⟨ψ, hψ, hp⟩ := extraction_of_frequently_atTop (not_eventually.mp hM)
    have htop := (tendsto_natCast_atTop_atTop (R := ℝ)).comp
      (hφ.tendsto_atTop.comp hψ.tendsto_atTop)
    have hl : Limit (x ∘ φ ∘ ψ) (ball d) := by
      refine ⟨ball_smooth _, fun j => hv.members _, fun n => ?_⟩
      filter_upwards [htop.eventually (eventually_ge_atTop M)] with j hj
      have eq := (ha (φ (ψ j))).resolve_left (fun hh => hp j (hj.trans hh))
      simp only [Function.comp_apply, eq]
      exact (ball_smooth d).near_self n
    obtain ⟨j, hj⟩ := (Metric.tendsto_nhds.mp
      (tr.vanish hl (ht.comp (hφ.tendsto_atTop.comp hψ.tendsto_atTop)) (.inr rfl)) ε he).exists
    rw [Real.dist_eq, sub_zero] at hj
    exact (hb _).not_ge hj.le

/-- A1.2, conditional on local spectral estimates. -/
theorem joint (tr : LocalTraces d) {C : Family d} (hc : CompactFamily C) : Joint C := by
  intro ε he
  obtain ⟨K, h⟩ := uniform_weyl tr hc ε he
  refine ⟨K, fun x hx hs hk ha => (normalized_err x hs ε).mpr (h x hx ?_ (.inl ?_))⟩
  · simpa [Test.freq, hs]
  · simpa [Test.ratio, hs]

/-- A1.3, with no restriction on the longest semiaxis. -/
theorem ellipsoid_weyl (tr : LocalTraces d) : EllipsoidWeyl d := by
  intro ε he
  obtain ⟨K, h⟩ := uniform_weyl tr (ball_smooth d).singleton ε he
  refine ⟨K, fun x hx hs hk => (normalized_err x hs ε).mpr (h x hx ?_ (.inr hx))⟩
  simpa [Test.freq, hs]

end Stacks.Stretch
end
