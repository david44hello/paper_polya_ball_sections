-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.BoxSection

@[expose] public noncomputable section

open Drum Set MeasureTheory Filter Topology
namespace Stacks.Boxes
open Stretch Infimum

variable {d m p : ℕ} {X Y : Set (Euc m)} {V : Set (Euc m × Euc p)} {k : ℝ}

/-- Only compact inclusion and outer convergence of the unexpanded bodies are used. -/
structure Shape (R : Run d m p) (V : Set (Euc m × Euc p)) : Prop where
  opened : IsOpen V
  bounded : Bornology.IsBounded V
  inner : ∀ K ⊆ V, IsCompact K → ∀ᶠ j in atTop, K ⊆ R.V j
  outer : ∀ W, closure V ⊆ W → IsOpen W → ∀ᶠ j in atTop, R.V j ⊆ W

namespace Shape
variable {R : Run d m p} (H : Shape R V) {y : Euc p}
include H

theorem below (hc : IsCompact (closure X)) (hs : closure X ⊆ slice V y) :
    ∃ O : Set (Euc p), IsOpen O ∧ Bornology.IsBounded O ∧ y ∈ O ∧
      X ×ˢ O ⊆ V ∧ ∀ᶠ j in atTop, X ×ˢ O ⊆ R.V j := by
  have ht : closure X ×ˢ {y} ⊆ V := by
    rintro ⟨u,v⟩ ⟨hu,hv⟩
    change v = y at hv
    subst v
    exact hs hu
  obtain ⟨A,B,_,ho,ha,hb,hab⟩ := generalized_tube_lemma hc isCompact_singleton H.opened ht
  obtain ⟨O,hO,hy,hsub,hc'⟩ := exists_open_between_and_isCompact_closure
    isCompact_singleton ho hb
  have hk := (Set.prod_mono ha hsub).trans hab
  have hle : X ×ˢ O ⊆ closure X ×ˢ closure O := Set.prod_mono subset_closure subset_closure
  exact ⟨O,hO,hc'.isBounded.subset subset_closure,hy (mem_singleton _),hle.trans hk,
    (H.inner _ hk (hc.prod hc')).mono fun _ h => hle.trans h⟩

theorem above (ho : IsOpen Y) (hs : slice (closure V) y ⊆ Y) :
    ∃ O : Set (Euc p), IsOpen O ∧ y ∈ O ∧ (∀ z ∈ V, z.2 ∈ O → z.1 ∈ Y) ∧
      ∀ᶠ j in atTop, ∀ z ∈ R.V j, z.2 ∈ O → z.1 ∈ Y := by
  let S := Prod.snd '' (closure V ∩ (Prod.fst ⁻¹' Yᶜ))
  have hc : IsCompact S := (H.bounded.isCompact_closure.inter_right
    (ho.isClosed_compl.preimage continuous_fst)).image continuous_snd
  have hy : y ∈ Sᶜ := by
    rintro ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩
    exact hv (hs hu)
  obtain ⟨O,hO,hy',hsub,_⟩ := exists_open_between_and_isCompact_closure isCompact_singleton
    hc.isClosed.isOpen_compl (singleton_subset_iff.mpr hy)
  let W := (Prod.fst ⁻¹' Y) ∪ (Prod.snd ⁻¹' (closure O)ᶜ)
  have hw : IsOpen W := (ho.preimage continuous_fst).union
    (isClosed_closure.isOpen_compl.preimage continuous_snd)
  have hW : closure V ⊆ W := by
    intro z hz
    exact or_iff_not_imp_left.mpr fun hn ht => hsub ht ⟨z,⟨hz,hn⟩,rfl⟩
  have hh (z : Euc m × Euc p) (hz : z ∈ W) (h : z.2 ∈ O) : z.1 ∈ Y :=
    hz.resolve_right fun hc => hc (subset_closure h)
  exact ⟨O,hO,hy' (mem_singleton _),fun z hz => hh z (hW (subset_closure hz)),
    (H.outer _ hW hw).mono fun _ h z hz => hh z (h hz)⟩

theorem at_regular (hr : Regular V y R.h) : R.Local (density V R.h) y := by
  intro ε he
  obtain ⟨X,hx,hc,hs,h₁⟩ := inner_approx R.hm R.hp (slice_open H.opened y)
    (slice_bdd H.bounded y) R.h (half_pos he)
  obtain ⟨Y,hy,hb,ht,h₂⟩ := hr.outer _ (half_pos he)
  obtain ⟨O,ho,hO,hy₀,hlo,hl⟩ := H.below hc hs
  obtain ⟨W,hw,hy₁,hhi,hh⟩ := H.above hy (hr.equality.trans ht)
  have hx' := hc.isBounded.subset (subset_closure (s := X))
  refine ⟨⟨O ∩ W,X,Y,ho.inter hw,hO.subset inter_subset_left,hx,hx',hy,hb,
    hl.mono fun _ h => (Set.prod_mono Subset.rfl inter_subset_left).trans h,
    hh.mono fun _ h z hz hz' => h z hz hz'.2,?_,?_⟩,hy₀,hy₁⟩
  · intro z hz
    have hz' : slice V z ⊆ Y := fun u hu => hhi (u,z) hu hz.2
    have hm := mono R.hm R.hp (slice_open H.opened z) hy hb hz' R.h
    unfold density at *
    linarith
  intro z hz
  have hz' : X ⊆ slice V z := fun u hu => hlo ⟨hu,hz.1⟩
  have hm := mono R.hm R.hp hx (slice_open H.opened z) (slice_bdd H.bounded z) hz' R.h
  unfold density at *
  linarith

end Shape
end Stacks.Boxes
