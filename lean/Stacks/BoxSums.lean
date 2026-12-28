-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.BoxCut

@[expose] public noncomputable section

open Drum Set MeasureTheory Filter Topology

namespace Stacks.Boxes
open Stretch Infimum
variable {d m p : ℕ} {ι : Type} [Fintype ι] {X : ι → Set (Euc m)} {O : ι → Set (Euc p)}
  {A : ℕ → Stretch.Map p} {k : ℝ}

theorem sections_continuous (hm : 0 < m) (hp : 0 < p) {Y : Set (Euc m)}
    (ho : IsOpen Y) (hb : Bornology.IsBounded Y) (k : ℝ) :
    ContinuousAt (sectionSum p Y) k := by
  rcases Y.eq_empty_or_nonempty with rfl | hn
  · have he : sectionSum p (∅ : Set (Euc m)) = fun _ => 0 := by
      funext t
      simp [sectionSum,rieszMean]
    rw [he]
    exact continuousAt_const
  have hy : IsBoundedPosOpen Y := ⟨ho,hb,ho.measure_pos _ hn⟩
  let s := (finite_spectrum hm hy.isFiniteVolOpen (k^2 + 1)).toFinset
  have he (t : ℝ) (ht : t^2 < k^2 + 1) : sectionSum p Y t = c p * ∑ i ∈ s, modes p Y t i :=
    sections_eq hp hy (fun i hi => (Set.Finite.mem_toFinset _).mpr (hi.trans ht).le)
  have h : Continuous (fun t => c p * ∑ i ∈ s, modes p Y t i) := by
    unfold modes
    have : 0 < (p:ℝ)/2 := by positivity
    fun_prop
  refine h.continuousAt.congr ?_
  filter_upwards [((continuous_id.pow 2).continuousAt (x := k)).eventually
    (gt_mem_nhds (lt_add_one (k^2)))] with t ht
  exact (he t ht).symm

def value (X : ι → Set (Euc m)) (O : ι → Set (Euc p)) (t : ℝ) :=
  ∑ i, sectionSum p (X i) t * vol (O i)

def terms (h : m+p=d) (A : Stretch.Map p) (X : ι → Set (Euc m)) (O : ι → Set (Euc p))
    (t : ℝ) := ∑ i, count (rect h (X i) (A '' O i)) t / jac A

structure Pieces (X : ι → Set (Euc m)) (O : ι → Set (Euc p)) : Prop where
  x_open : ∀ i, IsOpen (X i)
  x_bdd : ∀ i, Bornology.IsBounded (X i)
  y_open : ∀ i, IsOpen (O i)
  y_bdd : ∀ i, Bornology.IsBounded (O i)

namespace Pieces
variable (H : Pieces X O)
include H

omit [Fintype ι] in
theorem open_rect (h : m+p=d) (A : Stretch.Map p) (i) : IsOpen (rect h (X i) (A '' O i)) :=
  Boxes.rect_open h (H.x_open i) (A.isOpenMap _ (H.y_open i))

omit [Fintype ι] in
theorem bounded_rect (h : m+p=d) (A : Stretch.Map p) (i) :
    Bornology.IsBounded (rect h (X i) (A '' O i)) :=
  rect_bdd h (H.x_bdd i) (A.toContinuousLinearMap.lipschitzWith.isBounded_image (H.y_bdd i))

theorem limit (h : m+p=d) (hm : 0 < m) (hp : 0 < p) (ha : Expands A) (t : ℝ) :
    Tendsto (fun j => terms h (A j) X O t) atTop (𝓝 (value X O t)) :=
  tendsto_finsetSum _ fun i _ => Boxes.rect_limit h hm hp
    (H.x_open i) (H.x_bdd i) (H.y_open i) (H.y_bdd i) ha _

theorem continuous (hm : 0 < m) (hp : 0 < p) (k : ℝ) :
    ContinuousAt (value X O) k :=
  tendsto_finsetSum _ fun i _ =>
    (sections_continuous hm hp (H.x_open i) (H.x_bdd i) k).mul_const _

theorem below (hm : 0 < m) (hp : 0 < p) (hk : 0 < k) {a : ℝ} (ha : a < value X O k) :
    ∃ t : ℝ, 0 < t ∧ t < k ∧ a < value X O t := by
  obtain ⟨t,ht,hh⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT hk)).and
    ((H.continuous hm hp k).mono_left nhdsWithin_le_nhds |>.eventually_const_lt ha)).exists
  exact ⟨t,ht.1,ht.2,hh⟩

theorem above (hm : 0 < m) (hp : 0 < p) {b : ℝ} (hb : value X O k < b) :
    ∃ t : ℝ, k < t ∧ value X O t < b := by
  obtain ⟨t,ht,hh⟩ := ((eventually_mem_set.mpr
    (show Ioi k ∈ 𝓝[>] k from self_mem_nhdsWithin)).and
      ((H.continuous hm hp k).mono_left nhdsWithin_le_nhds |>.eventually_lt_const hb)).exists
  exact ⟨t,ht,hh⟩

end Pieces

theorem count_monotone {U : Set (Euc d)} (hd : 0 < d) (hu : IsBoundedPosOpen U)
    {s t : ℝ} (hs : 0 ≤ s) (ht : s ≤ t) : count U s ≤ count U t := by
  have hn := nonempty_of_measure_ne_zero hu.2.2.ne'
  unfold count
  rw [dirichletCount,dirichletCount,ite_eq_right hn.ne_empty,ite_eq_right hn.ne_empty]
  exact Nat.cast_le.mpr (Set.ncard_le_ncard
    (fun _ hi => le_trans hi (pow_le_pow_left₀ hs ht 2))
    (finite_spectrum hd hu.isFiniteVolOpen _))

end Stacks.Boxes
