-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.StretchUniform

@[expose] public section

noncomputable section
namespace Stacks.Stretch

open Drum MeasureTheory Filter Set Topology
open scoped ContDiff ENNReal
open Classical

variable {d m : ℕ} {x : ℕ → Test d}

/-- Local finiteness, stated separately because ncard alone does not imply it. -/
def Discrete (m : ℕ) : Prop :=
  ∀ U : Domain m, IsBoundedPosOpen U → ∀ E : ℝ, {i | dirichletEig0 U i ≤ E}.Finite

theorem Discrete.upper (h : Discrete m) {U : Domain m} (hu : IsBoundedPosOpen U)
    {k : ℝ} {r : ℕ → ℝ} (ht : Tendsto r atTop (𝓝 k)) :
    ∀ᶠ j in atTop, count U (r j) ≤ count U k := by
  have hl := ht.pow 2
  have hf := h U hu (k ^ 2 + 1)
  have hh : ∀ᶠ j in atTop, ∀ i ∈ {i | dirichletEig0 U i ≤ k ^ 2 + 1},
      dirichletEig0 U i ≤ r j ^ 2 → dirichletEig0 U i ≤ k ^ 2 := by
    rw [hf.eventually_all]
    intro i _
    by_cases hi : dirichletEig0 U i ≤ k ^ 2
    · exact Eventually.of_forall fun _ _ => hi
    · filter_upwards [hl.eventually_lt_const (lt_of_not_ge hi)] with j hj
      exact fun hj' => False.elim (hj.not_ge hj')
  filter_upwards [hh, hl.eventually_lt_const (lt_add_one (k ^ 2))] with j hj hj'
  have ne := (nonempty_of_measure_ne_zero hu.2.2.ne').ne_empty
  simp only [count, dirichletCount, ne, ite_false, Nat.cast_le]
  exact ncard_le_ncard (fun i hi => hj i (le_trans hi hj'.le) hi) (h _ hu _)

/-- Geometric extraction for the bounded-axis branch near the ball.
The dilation includes the original shortest-axis scale. -/
def BoundedImages (d : ℕ) : Prop := 3 ≤ d →
  ∀ (x : ℕ → Test d) (R k : ℝ), Limit x (ball d) →
    Tendsto (fun j => (x j).ratio 1) atTop (𝓝 R) →
    (∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop, (x j).middle ≤ 1 + δ) →
    0 < k → Tendsto (fun j => (x j).freq) atTop (𝓝 k) →
    ∃ (y : Test d) (φ : ℕ → ℕ) (r : ℕ → ℝ), y.U = ball d ∧ y.short = 1 ∧ y.middle = 1 ∧
      y.k = k ∧ StrictMono φ ∧ Tendsto r atTop (𝓝 1) ∧
      Tendsto (fun j => (x (φ j)).weight) atTop (𝓝 y.weight) ∧
      ∀ᶠ j in atTop, (x (φ j)).D ⊆ dilateSet ((x (φ j)).short * r j) y.D

def DilationComparison (d : ℕ) : Prop :=
  ∀ (a : Test d) (W : Domain d), IsBoundedPosOpen W → ∀ r : ℝ, 0 < r →
    a.D ⊆ dilateSet r W → count a.D a.k ≤ count W (r * a.k)

/-- Separate application of the parallel-ball-section theorem, including
the choice of section direction for an ellipsoid. -/
def RoundSections (d : ℕ) : Prop :=
  ∀ y : Test d, y.U = ball d → y.middle = 1 → y.Strict

theorem Small.bounded (h : Small x) (hd : 3 ≤ d) (dis : Discrete d) (dil : DilationComparison d)
    (geo : BoundedImages d) (rs : RoundSections d) (hu : Limit x (ball d))
    {R : ℝ} (hr : Tendsto (fun j => (x j).ratio 1) atTop (𝓝 R))
    (hm : ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop, (x j).middle ≤ 1 + δ)
    {k : ℝ} (hk : 0 < k) (ht : Tendsto (fun j => (x j).freq) atTop (𝓝 k)) : False := by
  obtain ⟨y, φ, r, hy, hs, hmid, rfl, hφ, ht', hw, hi⟩ := geo hd x R k hu hr hm hk ht
  have htφ : Tendsto (fun j => (x (φ j)).freq) atTop (𝓝 y.k) := ht.comp hφ.tendsto_atTop
  have hkr := htφ.mul ht'
  rw [mul_one] at hkr
  have hc : ∀ᶠ j in atTop, count (x (φ j)).D (x (φ j)).k ≤ count y.D y.k := by
    filter_upwards [hi, ht'.eventually_const_lt zero_lt_one, dis.upper y.domain hkr]
      with j hj hr' hj'
    apply (dil _ _ y.domain _ (mul_pos (x (φ j)).short_pos hr') hj).trans
    rw [mul_right_comm, ← Test.freq]
    exact hj'
  have hp := y.strict_iff.mp (rs y hy hmid)
  have hl := (htφ.const_add 1).mul
    ((tendsto_const_nhds (x := c d)).sub
      ((tendsto_const_nhds (x := count y.D y.k)).div hw y.weight_pos.ne'))
  have hhalf : y.deficit / 2 < (1 + y.k) * (c d - count y.D y.k / y.weight) := by
    have hh : y.deficit / 2 < y.deficit := by linarith
    simpa only [Test.deficit, Test.freq, hs, one_mul] using hh
  obtain ⟨j, hj, hj', hj''⟩ := ((hl.eventually_const_lt hhalf).and
    (hc.and (h.comp hφ _ (half_pos hp)))).exists
  apply (lt_asymm hj'' (hj.trans_le _))
  have hpos := (x (φ j)).freq_pos
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub_left (div_le_div_of_nonneg_right hj' (x (φ j)).weight_pos.le) _) (by positivity)

/-- A8.1. No compact neighborhood of the ball is assumed. -/
theorem stable (hd : 3 ≤ d) (s : Slab d) (tr : LocalTraces d) (box : BoxLimits d)
    (hp : PositiveProfiles (ball d) 1) (dis : Discrete d) (dil : DilationComparison d)
    (geo : BoundedImages d) (rs : RoundSections d) : Stable d := by
  by_contra hn
  unfold Stable at hn
  push Not at hn
  choose y hy hn' ha hb using fun n : ℕ => hn n n (1 / (n + 1 : ℝ)) (1 / (n + 1 : ℝ))
    (by positivity) (by positivity)
  have hl : Limit y (ball d) := by
    refine ⟨ball_smooth d, hy, fun n => ?_⟩
    filter_upwards [eventually_ge_atTop n] with j hj
    exact (hn' j).mono hj
  have h := small_of_diagonal hb
  rcases split_limit (fun j => (y j).ratio 1)
    (fun j => (div_pos (axis_pos (by omega) (by omega) _) (y j).short_pos).le) with
      hu | ⟨R, _, φ, hφ, hr⟩
  · exact h.stretched s tr box hl le_rfl (by omega) hu hp
  have hm : ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop, (y (φ j)).middle ≤ 1 + δ := by
    intro δ hδ
    have htop := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hφ.tendsto_atTop
    filter_upwards [htop.eventually (eventually_ge_atTop (R + 1)),
      hr.eventually_lt_const (lt_add_one R),
      hφ.tendsto_atTop.eventually (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hδ)]
      with j hj hj' hj''
    exact ((ha (φ j)).resolve_left fun hle => hj'.not_ge (hj.trans hle)).trans
      (add_le_add le_rfl hj''.le)
  rcases split_limit (fun j => (y (φ j)).freq) (fun j => (y (φ j)).freq_pos.le) with
    hk | ⟨k, hk, ψ, hψ, ht⟩
  · exact (h.comp hφ).high s tr (hl.comp hφ) hk (.inr rfl)
  rcases hk.eq_or_lt with rfl | hk
  · exact ((h.comp hφ).comp hψ).zero s ((hl.comp hφ).comp hψ) ht
  exact ((h.comp hφ).comp hψ).bounded hd dis dil geo rs ((hl.comp hφ).comp hψ)
    (hr.comp hψ.tendsto_atTop) (fun δ hδ => hψ.tendsto_atTop.eventually (hm δ hδ)) hk ht

theorem Stable.three (h : Stable 3) :
    ∃ (n : ℕ) (ε : ℝ), 0 < ε ∧ ∀ x : Test 3, Smooth x.U →
      Near (ball 3) x.U n → x.Gap ε := by
  obtain ⟨n, L, η, ε, hη, he, ht⟩ := h
  refine ⟨n, ε, he, fun x hx hn => ht x hx hn (.inr ?_)⟩
  change axis x.A 2 / axis x.A 2 ≤ 1 + η
  rw [div_self (axis_pos (by decide) (by decide) x.A).ne']
  exact le_add_of_nonneg_right hη.le

end Stacks.Stretch
end
