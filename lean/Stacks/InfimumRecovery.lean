-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.InfimumProducts
public import Stacks.Slabs

@[expose] public section

noncomputable section
namespace Stacks.Infimum

open Drum MeasureTheory Filter Set Topology Stacks.Stretch
open scoped ENNReal ContDiff
open Classical

/-!
## Approximation from above of the deficit

The lower count bound in the prescribed frame yields tests below
every strict upper bound on its profile, at arbitrarily large
stretch. This is also enough to prove the zero endpoint.
-/

variable {d q : ℕ} {C : Family d} {U : Set (Euc d)} {F : Frame d} {k : ℝ}

/-- All finite profiles, including the orthogonal factors carried by the charts. -/
def profiles (C : Family d) (q : ℕ) : Set ℝ :=
  {a | ∃ U ∈ C, ∃ F : Frame d, q ≤ F.p ∧ ∃ k : ℝ, 0 < k ∧ F.profile U k = a}

/-- Normalization of the shortest axis as in A5.1. Axis indices in
`Test.ratio` run from the largest down to the smallest. -/
def deficits (C : Family d) (q : ℕ) (L : ℝ) : Set ℝ :=
  {a | ∃ x : Test d, x.U ∈ C ∧ x.short = 1 ∧ L ≤ x.ratio q ∧ x.deficit = a}

/-- Test in the prescribed frame at a common scalar stretch r. -/
def scalar (F : Frame d) (hu : IsBoundedPosOpen U) (hk : 0 < k)
    (r : ℝ) (hr : 0 < r) : Test d :=
  ⟨dim_ge F, U, hu, stretch F r hr, k, hk⟩

theorem scalar_short (F : Frame d) (hu : IsBoundedPosOpen U) (hk : 0 < k)
    {r : ℝ} (hr : 0 < r) (hb : ∀ i, F.B i ≤ r) :
    (scalar F hu hk r hr).short = 1 := (stretch_axis F hr hb).1

theorem scalar_ratio (hu : IsBoundedPosOpen U) (hk : 0 < k) (hq : 1 ≤ q) (hp : q ≤ F.p)
    {r : ℝ} (hr : 0 < r) (hb : ∀ i, F.B i ≤ r) :
    (scalar F hu hk r hr).ratio q = r := by
  rw [Test.ratio, scalar_short _ _ _ _ hb, div_one]
  exact (stretch_axis F hr hb).2 q hq hp

theorem scalar_deficit (F : Frame d) (hu : IsBoundedPosOpen U) (hk : 0 < k)
    {r : ℝ} (hr : 0 < r) (hb : ∀ i, F.B i ≤ r) :
    (scalar F hu hk r hr).deficit = (1 + k) * (c d -
      (count (strip F U univ r) k / r^F.p) / (F.size U * k^d)) := by
  rw [Test.deficit, Test.freq, scalar_short _ _ _ _ hb, one_mul, Test.weight, Test.D,
    strip_univ _ _ hr]
  change (1 + k) * (c d - count (stretch F r hr '' U) k /
    (vol (stretch F r hr '' U) * k^d)) = _
  rw [stretch_vol F hu hr, mul_assoc, div_div]

/-- Recovery from above for the deficit. The count on an arbitrary long
stretch need not be evaluated exactly for this inequality. -/
theorem scalar_upper (F : Frame d) (hu : IsBoundedPosOpen U) (hk : 0 < k)
    {b : ℝ} (hb : F.profile U k < b) :
    ∀ᶠ r in atTop, ∀ hr : 0 < r, (scalar F hu hk r hr).deficit < b := by
  have hv : 0 < F.size U * k^d := mul_pos (F.size_pos hu) (pow_pos hk _)
  have hk' : 0 < 1 + k := by positivity
  rw [Frame.profile, mul_comm, ← lt_div_iff₀ hk', sub_lt_comm, lt_div_iff₀ hv] at hb
  have he : ∀ᶠ r : ℝ in atTop, ∀ i, F.B i ≤ r :=
    eventually_all.mpr fun i => eventually_ge_atTop _
  filter_upwards [he, scalar_lower F hu k hb] with r hr' hh
  intro hr
  rw [scalar_deficit F hu hk hr hr', mul_comm, ← lt_div_iff₀ hk', sub_lt_comm,
    lt_div_iff₀ hv]
  exact hh

theorem profile_nonempty (hc : CompactFamily C) (hq : 1 ≤ q) (hd : q < d) :
    (profiles C q).Nonempty := by
  obtain ⟨V, hv⟩ := hc.1
  obtain ⟨G, hg⟩ := frame_exists hq hd
  exact ⟨_, V, hv, G, hg, 1, one_pos, rfl⟩

theorem recovery (hc : CompactFamily C) (hq : 1 ≤ q)
    {a b : ℝ} (ha : a ∈ profiles C q) (hab : a < b) (L : ℝ) :
    ∃ t ∈ deficits C q L, t < b := by
  obtain ⟨V, hv, G, hp, t, ht, rfl⟩ := ha
  have hu := (hc.2.1 V hv).1
  have he : ∀ᶠ r : ℝ in atTop, ∀ i, G.B i ≤ r :=
    eventually_all.mpr fun i => eventually_ge_atTop _
  obtain ⟨r, hr, hb, hl, hs⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (he.and ((eventually_ge_atTop L).and (scalar_upper G hu ht hab)))).exists
  exact ⟨_, ⟨scalar G hu ht r hr, hv, scalar_short G hu ht hr hb,
    (scalar_ratio hu ht hq hp hr hb).symm ▸ hl, rfl⟩, hs hr⟩

theorem deficits_nonempty (hc : CompactFamily C) (hq : 1 ≤ q) (hd : q < d) (L : ℝ) :
    (deficits C q L).Nonempty := by
  obtain ⟨a, ha⟩ := profile_nonempty hc hq hd
  obtain ⟨t, ht, _⟩ := recovery hc hq ha (lt_add_one a) L
  exact ⟨t, ht⟩

theorem lower_of_tests (hc : CompactFamily C) (hq : 1 ≤ q)
    {L a : ℝ} (ha : a ∈ lowerBounds (deficits C q L)) :
    a ∈ lowerBounds (profiles C q) := by
  intro b hb
  by_contra! h
  obtain ⟨t, ht, h'⟩ := recovery hc hq hb h L
  exact h'.not_ge (ha ht)

theorem model_nonneg (F : Frame d) (U : Set (Euc d)) (k : ℝ) : 0 ≤ F.model U k :=
  integral_nonneg fun _ => sections_nonneg _ _ _

/-- In the slab gap the profile has exactly the zero-count value. -/
theorem profile_low (F : Frame d) (hu : IsBoundedPosOpen U)
    {R : ℝ} (hr : 0 < R) (hR : U ⊆ Metric.ball 0 R)
    (hk : 0 < k) (h : k < 1 / (2 * R)) : F.profile U k = (1 + k) * c d := by
  apply le_antisymm
  · exact mul_le_mul_of_nonneg_left (sub_le_self _
      (div_nonneg (model_nonneg F U k) (mul_pos (F.size_pos hu) (pow_pos hk _)).le))
      (by positivity)
  by_contra! hh
  have he : ∀ᶠ r : ℝ in atTop, ∀ i, F.B i ≤ r :=
    eventually_all.mpr fun i => eventually_ge_atTop _
  obtain ⟨r, hr', hb, hc⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (he.and (scalar_upper F hu hk hh))).exists
  let x := scalar F hu hk r hr'
  have hf : x.freq = k := by rw [Test.freq, scalar_short _ _ _ _ hb, one_mul]; rfl
  have hz := (Slabs.slab x.hd).low x R hr hR (hf ▸ h)
  have heq : x.deficit = (1 + k)*c d := by rw [Test.deficit, hz, hf, zero_div, sub_zero]
  exact (hc hr').ne heq

theorem profile_zero (F : Frame d) (hu : IsBoundedPosOpen U) :
    Tendsto (F.profile U) (𝓝[>] 0) (𝓝 (c d)) := by
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_ball 0).mp hu.2.1
  let R := 1 + |r|
  have hR : 0 < R := by unfold R; positivity
  have hs : U ⊆ Metric.ball 0 R := hr.trans (Metric.ball_subset_ball
    ((le_abs_self r).trans (lt_one_add _).le))
  have ht : Tendsto (fun k : ℝ => (1 + k)*c d) (𝓝[>] 0) (𝓝 (c d)) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add
      (show Tendsto (fun k : ℝ => k) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds)).mul_const (c d)
  refine ht.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < 1 / (2 * R))] with k hk
  exact (profile_low F hu hR hs hk.1 hk.2).symm

end Stacks.Infimum
end
