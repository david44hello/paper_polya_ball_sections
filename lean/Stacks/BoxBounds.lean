-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.BoxSums

@[expose] public noncomputable section

open Drum Set MeasureTheory Filter Topology

namespace Stacks.Boxes
open Stretch
variable {d m p : ℕ} {ι : Type} [Fintype ι] {X : ι → Set (Euc m)} {O : ι → Set (Euc p)}
  {A : ℕ → Stretch.Map p} {k : ℝ}

structure Run (d m p : ℕ) where
  dim : m + p = d
  hm : 0 < m
  hp : 0 < p
  A : ℕ → Stretch.Map p
  expands : Expands A
  V : ℕ → Set (Euc m × Euc p)
  good : ∀ j, IsBoundedPosOpen (region dim (A j) (V j))
  k : ℕ → ℝ
  h : ℝ
  pos : 0 < h
  freq : Tendsto k atTop (𝓝 h)

namespace Run
variable (R : Run d m p)

def seq (j : ℕ) :=
  count (region R.dim (R.A j) (R.V j)) (R.k j) / jac (R.A j)

theorem lower (H : Pieces X O) (hj : Pairwise fun i j => Disjoint (O i) (O j))
    (hsub : ∀ᶠ j in atTop, ∀ i, X i ×ˢ O i ⊆ R.V j)
    {a : ℝ} (ha : a < value X O R.h) : ∀ᶠ j in atTop, a < R.seq j := by
  obtain ⟨t,ht,hk,hv⟩ := H.below R.hm R.hp R.pos ha
  have hd : 0 < d := by have := R.dim; have := R.hp; omega
  filter_upwards [hsub,R.freq.eventually_const_lt hk,
    (H.limit R.dim R.hm R.hp R.expands t).eventually_const_lt hv] with j hs hk' hl
  refine hl.trans_le (le_trans ?_ (div_le_div_of_nonneg_right
    (count_monotone hd (R.good j) ht.le hk'.le) (jac_pos (R.A j)).le))
  have hs' (i) : rect R.dim (X i) (R.A j '' O i) ⊆ region R.dim (R.A j) (R.V j) := by
    rw [← region_prod]
    exact preimage_mono (hs i)
  have hdj : Pairwise fun i l => Disjoint (rect R.dim (X i) (R.A j '' O i))
      (rect R.dim (X l) (R.A j '' O l)) := by
    intro i l hil
    rw [← region_prod,← region_prod]
    exact disjoint_left.mpr fun _ hz hw => disjoint_left.mp (hj hil) hz.2 hw.2
  unfold terms count
  rw [← Finset.sum_div, ← Nat.cast_sum]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
    (sum_trials hd (H.open_rect _ _) (R.good j) hs' hdj _)) (jac_pos _).le

theorem upper (H : Pieces X O) {K : Set (Euc p)} (hc : IsClosed K) (hu : K ⊆ ⋃ i, O i)
    (hK : ∀ᶠ j in atTop, ∀ z ∈ R.V j, z.2 ∈ K)
    (hsub : ∀ᶠ j in atTop, ∀ i, ∀ z ∈ R.V j, z.2 ∈ O i → z.1 ∈ X i)
    {b : ℝ} (hb : value X O R.h < b) : ∀ᶠ j in atTop, R.seq j < b := by
  obtain ⟨t,ht,hv⟩ := H.above R.hm R.hp hb
  obtain ⟨Q⟩ := squares hc H.y_open hu
  have hd : 0 < d := by have := R.dim; have := R.hp; omega
  have hg : R.h^2 < t^2 := pow_lt_pow_left₀ ht R.pos.le (by decide)
  let δ := (t^2 - R.h^2)/2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hg)
  have hm : R.h^2 + δ < t^2 := by unfold δ; linarith
  filter_upwards [hK,hsub,cutting R.dim Q H.y_bdd R.expands hδ,
    ((R.freq.pow 2).add_const δ).eventually_lt_const hm,
    (H.limit R.dim R.hm R.hp R.expands t).eventually_lt_const hv] with j hj hs hf hk' hl
  obtain ⟨P⟩ := hf _ _ hj hs
  have he := P.upper hd (R.good j).1 (R.good j).2.1
    (H.open_rect _ _) (H.bounded_rect _ _) hk'
  apply lt_of_le_of_lt _ hl
  unfold seq terms count
  rw [← Finset.sum_div,← Nat.cast_sum]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr he) (jac_pos _).le

end Run
end Stacks.Boxes
