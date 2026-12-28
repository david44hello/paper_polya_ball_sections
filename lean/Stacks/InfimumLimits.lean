-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.InfimumDiagonal

@[expose] public section

noncomputable section
namespace Stacks.Infimum

open Drum MeasureTheory Filter Set Topology Stacks.Stretch
open scoped ENNReal ContDiff
open Classical

/-!
## Compactness, lower bounds and real infima

First classify the subsequential limits of escaping tests. A uniform
lower bound for a whole tail follows by contradiction and transfers
to all profiles. Only then do we take real infima.
-/

variable {d q : ℕ} {C : Family d} {U : Set (Euc d)}
  {x : ℕ → Test d} {a b : ℝ}

/-- The finite and two endpoint alternatives for the limiting deficit. -/
def LimitValue (C : Family d) (q : ℕ) (b : ℝ) : Prop :=
  b ∈ profiles C q ∨ b = c d ∨
    (0 < b ∧ ∃ U ∈ C, ∀ k : ℕ → ℝ, (∀ n, 0 < k n) → Tendsto k atTop atTop →
      ∃ G : ℕ → Frame d, (∀ n, q ≤ (G n).p ∧ Integrable ((G n).density U (k n))) ∧
        Tendsto (fun n => (G n).profile U (k n)) atTop (𝓝 b))

theorem LimitValue.positive (h : LimitValue C q b) (hp : ∀ a ∈ profiles C q, 0 < a) :
    0 < b := by
  rcases h with h | rfl | h
  · exact hp _ h
  · exact c_pos d
  exact h.1

theorem LimitValue.mem_closure (h : LimitValue C q b) (hc : CompactFamily C)
    (hq : 1 ≤ q) (hd : q < d) : b ∈ closure (profiles C q) := by
  rcases h with h | rfl | ⟨_, V, hv, H⟩
  · exact subset_closure h
  · obtain ⟨V, hv⟩ := hc.1
    obtain ⟨G, hg⟩ := frame_exists hq hd
    apply mem_closure_of_tendsto (profile_zero G (hc.2.1 _ hv).1)
    filter_upwards [self_mem_nhdsWithin] with k hk
    exact ⟨V, hv, G, hg, k, hk, rfl⟩
  let k := fun n : ℕ => (n : ℝ) + 1
  have hp (n) : 0 < k n := by unfold k; positivity
  obtain ⟨G, hg, ht⟩ := H k hp (tendsto_atTop_mono (fun _ => (lt_add_one _).le)
    tendsto_natCast_atTop_atTop)
  exact mem_closure_of_tendsto ht (Eventually.of_forall fun n =>
    ⟨V, hv, G n, (hg n).1, k n, hp n, rfl⟩)

theorem zero_limit (h : Limit x U)
    (hk : Tendsto (fun n => (x n).freq) atTop (𝓝 0)) :
    Tendsto (fun n => (x n).deficit) atTop (𝓝 (c d)) := by
  obtain ⟨R, hr, hR⟩ := h.enclosure
  have ht := ((tendsto_const_nhds (x := (1 : ℝ))).add hk).mul_const (c d)
  simp only [add_zero, one_mul] at ht
  refine ht.congr' ?_
  filter_upwards [hR, hk.eventually_lt_const (show 0 < 1 / (2 * R) by positivity)] with n hn hk'
  simp only [Test.deficit, (Slabs.slab (x n).hd).low _ _ hr hn hk', zero_div, sub_zero]

/-- Compactness of the scalar deficits along *every* escaping sequence,
including tests at arbitrary original scales. -/
theorem subsequence (tr : LocalPatches d) (box : SplitBoxes d)
    (hc : CompactFamily C) (hq : 1 ≤ q) (hd : q < d)
    (hx : ∀ n, (x n).U ∈ C) (hl : Long x q) :
    ∃ b : ℝ, LimitValue C q b ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => (x (φ n)).deficit) atTop (𝓝 b) := by
  obtain ⟨V, hv, φ, hφ, hu⟩ := extract_limit hc hx
  have hr := hl.comp hφ
  rcases split_limit (fun n => (x (φ n)).freq) (fun _ => (x _).freq_pos.le) with
    hk | ⟨k, hk, ψ, hψ, ht⟩
  · obtain ⟨b, ψ, hψ, hb⟩ := boundary_subseq tr hc (fun j => hx (φ j)) hq hr
    have hv' := hu.comp hψ
    refine ⟨b, .inr (.inr ⟨boundary_pos hv' hb, V, hv, fun _ hp h =>
      high_diagonal tr box hv' hq hd (hr.comp hψ) hb hp h⟩), φ ∘ ψ, hφ.comp hψ, ?_⟩
    exact high_limit tr hv' hq (hr.comp hψ) (hk.comp hψ.tendsto_atTop) hb
  rcases hk.eq_or_lt with rfl | hpos
  · exact ⟨_, .inr (.inl rfl), φ ∘ ψ, hφ.comp hψ, zero_limit (hu.comp hψ) ht⟩
  obtain ⟨G, ξ, hg, hξ, _, ht'⟩ := box.limits.profile_limit (hu.comp hψ) hq hd
    (hr.comp hψ) hpos ht
  exact ⟨_, .inl ⟨V, hv, G, hg, k, hpos, rfl⟩, φ ∘ ψ ∘ ξ, hφ.comp (hψ.comp hξ), ht'⟩

/-- In particular no sequence can tend to minus infinity as the
q-th largest ratio tends to infinity. -/
theorem no_escape (tr : LocalPatches d) (box : SplitBoxes d)
    (hc : CompactFamily C) (hq : 1 ≤ q) (hd : q < d)
    (hx : ∀ n, (x n).U ∈ C) (hl : Long x q) :
    ¬ Tendsto (fun n => (x n).deficit) atTop atBot := by
  intro hn
  obtain ⟨b, _, φ, hφ, hb⟩ := subsequence tr box hc hq hd hx hl
  obtain ⟨n, hn', hn''⟩ := ((hb.eventually_const_lt (sub_one_lt b)).and
    ((hn.comp hφ.tendsto_atTop).eventually (eventually_le_atBot (b - 1)))).exists
  exact hn'.not_ge hn''

/-- A lower bound for the entire tail, in the original units of each test. -/
def Floor (C : Family d) (q : ℕ) (L a : ℝ) : Prop :=
  ∀ x : Test d, x.U ∈ C → L ≤ x.ratio q → a ≤ x.deficit

theorem Floor.lower (h : Floor C q b a) {L : ℝ} (hl : b ≤ L) :
    a ∈ lowerBounds (deficits C q L) := by
  rintro _ ⟨x, hx, _, hr, rfl⟩
  exact h x hx (hl.trans hr)

/-- Proved before taking any real infimum on the two sides. -/
theorem uniform_floor (tr : LocalPatches d) (box : SplitBoxes d)
    (hc : CompactFamily C) (hq : 1 ≤ q) (hd : q < d) :
    ∃ L a : ℝ, Floor C q L a := by
  by_contra! hn
  unfold Floor at hn
  push Not at hn
  choose y hy hr ha using fun n : ℕ => hn (n : ℝ) (-(n : ℝ))
  have hl : Long y q := tendsto_atTop_mono hr tendsto_natCast_atTop_atTop
  apply no_escape tr box hc hq hd hy hl
  refine tendsto_atBot.mpr fun a => ?_
  filter_upwards [tendsto_atTop.mp tendsto_natCast_atTop_atTop (-a)] with n hn'
  exact (ha n).le.trans (neg_le.mp hn')

theorem profiles_bdd (tr : LocalPatches d) (box : SplitBoxes d)
    (hc : CompactFamily C) (hq : 1 ≤ q) (hd : q < d) :
    BddBelow (profiles C q) := by
  obtain ⟨L, a, ha⟩ := uniform_floor tr box hc hq hd
  exact ⟨a, lower_of_tests hc hq (ha.lower le_rfl)⟩

theorem floor_below (tr : LocalPatches d) (box : SplitBoxes d)
    (hc : CompactFamily C) (hq : 1 ≤ q) (hd : q < d)
    (ha : a < sInf (profiles C q)) : ∃ L, Floor C q L a := by
  by_contra! hn
  unfold Floor at hn
  push Not at hn
  choose y hy hr he using fun n : ℕ => hn (n : ℝ)
  have hl : Long y q := tendsto_atTop_mono hr tendsto_natCast_atTop_atTop
  obtain ⟨t, ht, φ, _, hφ⟩ := subsequence tr box hc hq hd hy hl
  have hs : profiles C q ⊆ Ici (sInf (profiles C q)) :=
    fun _ h => csInf_le (profiles_bdd tr box hc hq hd) h
  have hh : sInf (profiles C q) ≤ t :=
    closure_minimal hs isClosed_Ici (ht.mem_closure hc hq hd)
  exact ha.not_ge (hh.trans (le_of_tendsto' hφ fun n => (he _).le))

/-- A genuine tail of nonempty bounded-below sets. -/
theorem proper_tails (tr : LocalPatches d) (box : SplitBoxes d)
    (hc : CompactFamily C) (hq : 1 ≤ q) (hd : q < d) :
    ∀ᶠ L in atTop, (deficits C q L).Nonempty ∧ BddBelow (deficits C q L) := by
  obtain ⟨L, a, h⟩ := uniform_floor tr box hc hq hd
  filter_upwards [eventually_ge_atTop L] with M hm
  exact ⟨deficits_nonempty hc hq hd M, a, h.lower hm⟩

theorem limit_infimum (tr : LocalPatches d) (box : SplitBoxes d)
    (hc : CompactFamily C) (hq : 1 ≤ q) (hd : q < d) :
    Tendsto (fun L : ℝ => sInf (deficits C q L)) atTop (𝓝 (sInf (profiles C q))) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨t, ht, ht'⟩ := exists_between ha
    obtain ⟨L, h⟩ := floor_below tr box hc hq hd ht'
    filter_upwards [eventually_ge_atTop L] with M hm
    exact ht.trans_le (le_csInf (deficits_nonempty hc hq hd M) (h.lower hm))
  intro b hb
  filter_upwards [proper_tails tr box hc hq hd] with L hL
  exact lt_of_le_of_lt (le_csInf (profile_nonempty hc hq hd)
    (lower_of_tests (L := L) hc hq (fun _ h => csInf_le hL.2 h))) hb

/-- An actual minimizing sequence of normalized tests. The lower
estimate for the sequence does not use totalized real infima of tails. -/
theorem minimizing (tr : LocalPatches d) (box : SplitBoxes d)
    (hc : CompactFamily C) (hq : 1 ≤ q) (hd : q < d) :
    ∃ y : ℕ → Test d, (∀ n, (y n).U ∈ C ∧ (y n).short = 1 ∧ (n : ℝ) ≤ (y n).ratio q) ∧
      Tendsto (fun n => (y n).deficit) atTop (𝓝 (sInf (profiles C q))) := by
  let a := sInf (profiles C q)
  have h (n : ℕ) : ∃ t : Test d, t.U ∈ C ∧ t.short = 1 ∧ (n : ℝ) ≤ t.ratio q ∧
      t.deficit < a + 1 / (n + 1 : ℝ) := by
    obtain ⟨b, hb, hb'⟩ := exists_lt_of_csInf_lt (profile_nonempty hc hq hd)
      (show a < a + 1 / (n + 1 : ℝ) from lt_add_of_pos_right _ (by positivity))
    obtain ⟨_, ⟨t, ht, hs, hr, rfl⟩, he⟩ := recovery hc hq hb hb' n
    exact ⟨t, ht, hs, hr, he⟩
  choose y hy hs hr he using h
  refine ⟨y, fun n => ⟨hy n, hs n, hr n⟩, tendsto_order.mpr ⟨?_, ?_⟩⟩
  · intro t ht
    obtain ⟨s, h1, h2⟩ := exists_between ht
    obtain ⟨L, hL⟩ := floor_below tr box hc hq hd h2
    filter_upwards [tendsto_atTop.mp tendsto_natCast_atTop_atTop L] with n hn
    exact h1.trans_le (hL _ (hy n) (hn.trans (hr n)))
  intro t ht
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const
    (sub_pos.mpr ht)] with n hn
  exact (he n).trans (by change 1 / ((n : ℝ) + 1) < t-a at hn; linarith)

theorem minimum_alternatives (tr : LocalPatches d) (box : SplitBoxes d)
    (hc : CompactFamily C) (hq : 1 ≤ q) (hd : q < d) :
    LimitValue C q (sInf (profiles C q)) := by
  obtain ⟨y, hy, h⟩ := minimizing tr box hc hq hd
  have hl : Long y q := tendsto_atTop_mono (fun n => (hy n).2.2) tendsto_natCast_atTop_atTop
  obtain ⟨b, hb, φ, hφ, ht⟩ := subsequence tr box hc hq hd (fun n => (hy n).1) hl
  rwa [tendsto_nhds_unique (h.comp hφ.tendsto_atTop) ht]

theorem profiles_pos (tr : LocalPatches d) (box : SplitBoxes d)
    (hc : CompactFamily C) (hq : 1 ≤ q) (hd : q < d)
    (hp : ∀ U ∈ C, PositiveProfiles U q) : 0 < sInf (profiles C q) := by
  apply (minimum_alternatives tr box hc hq hd).positive
  rintro _ ⟨V, hv, G, hg, k, hk, rfl⟩
  exact hp V hv G hg k hk (approximate G (hc.2.1 _ hv).1 k).1

end Stacks.Infimum
end
