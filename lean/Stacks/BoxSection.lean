-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.BoxConverge
public import Stacks.OuterMotion

@[expose] public noncomputable section

open Drum Set MeasureTheory Filter Topology
open scoped ContDiff

namespace Stacks.Boxes
open Stretch Infimum

variable {d m p : ℕ} {X Y : Set (Euc m)} {V : Set (Euc m × Euc p)} {k : ℝ}

def slice (V : Set (Euc m × Euc p)) (y : Euc p) := {x | (x,y) ∈ V}
def density (V : Set (Euc m × Euc p)) (k : ℝ) (y : Euc p) := sectionSum p (slice V y) k

theorem slice_open (hv : IsOpen V) (y : Euc p) : IsOpen (slice V y) :=
  hv.preimage (continuous_id.prodMk continuous_const)

theorem slice_bdd (hb : Bornology.IsBounded V) (y : Euc p) :
    Bornology.IsBounded (slice V y) :=
  (hb.isCompact_closure.image continuous_fst).isBounded.subset
    (fun x hx => ⟨(x,y),subset_closure hx,rfl⟩)

theorem mono (hm : 0 < m) (hp : 0 < p) (hx : IsOpen X) (hy : IsOpen Y)
    (hb : Bornology.IsBounded Y) (h : X ⊆ Y) (k : ℝ) :
    sectionSum p X k ≤ sectionSum p Y k := by
  rcases Y.eq_empty_or_nonempty with rfl | hn
  · rw [Set.subset_empty_iff.mp h]
  exact sections_mono hm hp hx ⟨hy,hb,hy.measure_pos volume hn⟩ h k

theorem inner_approx (hm : 0 < m) (hp : 0 < p) (ho : IsOpen X)
    (hb : Bornology.IsBounded X) (k : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ Y : Set (Euc m), IsOpen Y ∧ IsCompact (closure Y) ∧ closure Y ⊆ X ∧
      sectionSum p X k - ε ≤ sectionSum p Y k := by
  rcases X.eq_empty_or_nonempty with rfl | hn
  · exact ⟨∅,isOpen_empty,by simp,by simp,sub_le_self _ he.le⟩
  have hx : IsBoundedPosOpen X := ⟨ho,hb,ho.measure_pos _ hn⟩
  obtain ⟨g,hg,hr,hs,_⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    ho isClosed_empty (empty_subset _)
  have hpos (x) : x ∈ X ↔ 0 < g x := by
    rw [← hs,Function.mem_support]
    exact ⟨fun h => (hr (mem_range_self x)).1.lt_of_ne h.symm,fun h => h.ne'⟩
  let Y := fun n => {z | Bounded.margin n < g z}
  have hY (n) : IsOpen (Y n) := isOpen_lt continuous_const hg.continuous
  have hc (n) : closure (Y n) ⊆ X := by
    have hb : Y n ⊆ {z | Bounded.margin n ≤ g z} := fun z hz => (show Bounded.margin n < g z from hz).le
    exact fun z hz => (hpos z).mpr ((Bounded.margin_pos n).trans_le
      (closure_minimal hb (isClosed_le continuous_const hg.continuous) hz))
  have sub (n) : Y n ⊆ X := subset_closure.trans (hc n)
  have hh : ∀ K ⊆ X, IsCompact K → ∀ᶠ n in atTop, K ⊆ Y n := by
    intro K hk hK
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact Eventually.of_forall fun _ => empty_subset _
    obtain ⟨z,hz,hmin⟩ := hK.exists_isMinOn hne hg.continuous.continuousOn
    filter_upwards [Bounded.margin_zero.eventually_lt_const ((hpos z).mp (hk hz))] with n hn
    exact fun x h => hn.trans_le (hmin h)
  obtain ⟨n,ht⟩ := ((sections_exhaustion hm hp hx hY sub hh k).eventually_const_lt
    (sub_lt_self _ he)).exists
  exact ⟨Y n,hY n,(hb.subset (sub n)).isCompact_closure,hc n,ht.le⟩

/-- The two properties of a regular fiber used in the enclosure argument. -/
structure Regular (V : Set (Euc m × Euc p)) (y : Euc p) (k : ℝ) : Prop where
  equality : slice (closure V) y ⊆ closure (slice V y)
  outer : ∀ ε : ℝ, 0 < ε → ∃ Y : Set (Euc m), IsOpen Y ∧ Bornology.IsBounded Y ∧
    closure (slice V y) ⊆ Y ∧ sectionSum p Y k ≤ density V k y + ε

theorem regular_smooth (hm : 0 < m) (hp : 0 < p) {y : Euc p} (hk : 0 < k)
    (h : slice (closure V) y ⊆ closure (slice V y))
    (hs : (slice V y).Nonempty → Smooth (slice V y)) :
    Regular V y k := by
  refine ⟨h,fun ε he => ?_⟩
  rcases (slice V y).eq_empty_or_nonempty with hz | hn
  · exact ⟨∅,isOpen_empty,Bornology.isBounded_empty,by simp [hz],
      by rw [density,hz]; exact le_add_of_nonneg_right he.le⟩
  obtain ⟨Y,hy,hsub,hv⟩ := outer_approx hm hp (hs hn) k hk ε he
  exact ⟨Y,hy.1,hy.2.1,hsub,hv⟩

end Stacks.Boxes
