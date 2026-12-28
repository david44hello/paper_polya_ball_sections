-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.StretchProfiles

@[expose] public section

noncomputable section
namespace Stacks.Stretch

open Drum MeasureTheory Filter Set Topology
open scoped ContDiff ENNReal
open Classical

variable {d q : ℕ} {x : ℕ → Test d} {U : Domain d} {C : Family d}

/-- The elementary slab Poincaré and directional divergence inequalities
are still required for the variational spectrum and Euclidean area. -/
structure Slab (d : ℕ) : Prop where
  low : ∀ (a : Test d) (R : ℝ), 0 < R → a.U ⊆ Metric.ball 0 R →
    a.freq < 1 / (2 * R) → count a.D a.k = 0
  area : ∀ (a : Test d) (R : ℝ), Smooth a.U → 0 < R → a.U ⊆ Metric.ball 0 R →
    vol a.D ≤ R * (a.short * area a.D)

theorem Limit.enclosure (h : Limit x U) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ j in atTop, (x j).U ⊆ Metric.ball 0 R := by
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_ball 0).mp h.smooth.1.2.1
  refine ⟨1 + |r|, by positivity, ?_⟩
  filter_upwards [h.conv 0] with j hj
  obtain ⟨_, e, _, _, _, eq, _, he⟩ := hj
  rw [← eq]
  rintro _ ⟨z, hz, rfl⟩
  have ht := he 0 le_rfl z
  rw [norm_iteratedFDeriv_zero, ← dist_eq_norm] at ht
  simp only [Nat.cast_zero, zero_add, div_one] at ht
  exact (dist_triangle _ z _).trans_lt (add_lt_add ht ((Metric.mem_ball.mp (hr hz)).trans_le
    (le_abs_self r)))

/-- A violating sequence need not have nonnegative deficits. -/
def Small (x : ℕ → Test d) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, (x j).deficit < ε

theorem Small.comp (h : Small x) {φ : ℕ → ℕ} (hp : StrictMono φ) : Small (x ∘ φ) :=
  fun ε he => hp.tendsto_atTop.eventually (h ε he)

theorem small_of_diagonal (h : ∀ j, ¬ (x j).Gap (1 / (j + 1 : ℝ))) : Small x := by
  intro ε he
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const he] with j hj
  exact lt_trans (lt_of_not_ge (mt ((x j).gap_iff _).mpr (h j))) hj

theorem Small.impossible (h : Small x) {a : ℝ} (ha : 0 < a)
    (hl : Tendsto (fun j => (x j).deficit) atTop (𝓝 a)) : False := by
  obtain ⟨_, h₁, h₂⟩ := ((h (a / 2) (by positivity)).and
    (hl.eventually_const_lt (show a/2 < a by linarith))).exists
  exact h₁.not_ge h₂.le

theorem Small.zero (h : Small x) (s : Slab d) (hu : Limit x U)
    (hk : Tendsto (fun j => (x j).freq) atTop (𝓝 0)) : False := by
  obtain ⟨R, hr, hR⟩ := hu.enclosure
  obtain ⟨j, hj, hj', hj''⟩ := ((h (c d) (c_pos d)).and (hR.and
    (hk.eventually_lt_const (show 0 < 1 / (2 * R) by positivity)))).exists
  rw [Test.deficit, s.low _ _ hr hj' hj'', zero_div, sub_zero] at hj
  nlinarith [mul_pos (x j).freq_pos (c_pos d)]

theorem Small.high (h : Small x) (s : Slab d) (tr : LocalTraces d) (hu : Limit x U)
    (hk : Tendsto (fun j => (x j).freq) atTop atTop)
    (ha : Tendsto (fun j => (x j).ratio 1) atTop atTop ∨ U = ball d) : False := by
  obtain ⟨R, hr, hR⟩ := hu.enclosure
  let b := c (d - 1) / 4 * (1 / R)
  have hb : 0 < b := by have := c_pos (d - 1); unfold b; positivity
  obtain ⟨j, hj, hj', he⟩ := ((h (b/2) (by positivity)).and
    (hR.and ((tr.vanish hu hk ha).eventually_lt_const (show 0 < b/2 by positivity)))).exists
  have ha' : b ≤ (x j).boundaryCoeff := by
    apply mul_le_mul_of_nonneg_left _ (by have := c_pos (d-1); positivity)
    rw [div_le_div_iff₀ hr (vol_pos (x j).domain), one_mul, mul_comm _ R]
    exact s.area _ _ (hu.members j) hr hj'
  rw [Test.err_eq] at he
  let a := c d - count (x j).D (x j).k / (x j).weight
  have hprod : b/2 < (x j).freq * a := by unfold a; linarith
  have hp := pos_of_mul_pos_right ((half_pos hb).trans hprod) (x j).freq_pos.le
  change (1 + (x j).freq) * a < b / 2 at hj
  linarith

def PositiveProfiles (U : Domain d) (q : ℕ) : Prop :=
  ∀ (F : Frame d), q ≤ F.p → ∀ k : ℝ, 0 < k →
    Integrable (F.density U k) → 0 < F.profile U k

theorem Small.stretched (h : Small x) (s : Slab d) (tr : LocalTraces d) (box : BoxLimits d)
    (hu : Limit x U) (hq : 1 ≤ q) (hd : q < d)
    (ha : Tendsto (fun j => (x j).ratio q) atTop atTop)
    (hp : PositiveProfiles U q) : False := by
  rcases split_limit (fun j => (x j).freq) (fun j => (x j).freq_pos.le) with
    hk | ⟨k, hk, φ, hφ, ht⟩
  · exact h.high s tr hu hk (.inl (tendsto_atTop_mono (fun j => (x j).ratio_le hq) ha))
  rcases hk.eq_or_lt with rfl | hpos
  · exact (h.comp hφ).zero s (hu.comp hφ) ht
  obtain ⟨F, ψ, hf, hψ, hi, hl⟩ := box.profile_limit (hu.comp hφ) hq hd
    (ha.comp hφ.tendsto_atTop) hpos ht
  exact ((h.comp hφ).comp hψ).impossible (hp F hf k hpos hi) hl

/-- The strictness criterion needs neither a uniform lower bound on the profiles
as an assumption nor the stronger formula for their exact infimum. -/
theorem main_of_profiles (s : Slab d) (tr : LocalTraces d) (box : BoxLimits d)
    (hc : CompactFamily C) (hq : 1 ≤ q) (hd : q < d)
    (hp : ∀ U ∈ C, PositiveProfiles U q) : Main C q := by
  by_contra hn
  unfold Main at hn
  push Not at hn
  choose y hy ha hb using fun n : ℕ => hn n (1 / (n + 1 : ℝ)) (by positivity)
  obtain ⟨V, hv, φ, hφ, hl⟩ := extract_limit hc hy
  have ht := tendsto_atTop_mono ha (tendsto_natCast_atTop_atTop (R := ℝ))
  exact ((small_of_diagonal hb).comp hφ).stretched s tr box hl hq hd
    (ht.comp hφ.tendsto_atTop) (hp V hv)

theorem Main.strict (h : Main C 1) (hu : U ∈ C) : StrictFixed U := by
  obtain ⟨L, ε, he, hm⟩ := h
  exact ⟨L, fun a ha hl => a.strict_iff.mpr
    (he.trans_le ((a.gap_iff ε).mp (hm a (ha ▸ hu) hl)))⟩

end Stacks.Stretch
end
