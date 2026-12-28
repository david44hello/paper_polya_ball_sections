-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.MicroUniform

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Short Stacks.Jets Metric
open scoped ContDiff RealInnerProductSpace
namespace Stacks.Micro
variable {d : ℕ} {D K : Set (Euc d)} {U : ℕ → Set (Euc d)}

theorem local_const {x : Euc d} (hx : x ∉ frontier D) :
    ∀ᶠ u in 𝓝 x, u ∈ D ↔ x ∈ D := by
  by_cases h : x ∈ closure D
  · have hi : x ∈ interior D := by_contra fun hn => hx ⟨h,hn⟩
    filter_upwards [mem_interior_iff_mem_nhds.mp hi] with u hu
    exact iff_of_true hu (interior_subset hi)
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h] with u hu
  exact iff_of_false (fun ha => hu (subset_closure ha)) (fun ha => h (subset_closure ha))

/-- Keep a prescribed compact interior observation set pointwise fixed. -/
theorem protected_motion (H : LocalWalls U D) (hk : IsCompact K)
    {L : Set (Euc d)} (hl : IsCompact L) (hi : L ⊆ D) :
    ∃ G : Euc d × ℝ → Euc d, ContDiff ℝ ∞ G ∧ (∀ x, G (x,0) = x) ∧
      HasCompactSupport (fun p => G p - p.1) ∧ (∀ x ∈ L, ∀ s, G (x,s) = x) ∧
      ∀ x ∈ K ∩ frontier D, ∀ᶠ p in 𝓝 (x,(0:ℝ)), H.f (G p) = H.f p.1 + p.2 := by
  have hm := hk.inter_right (isClosed_frontier (s := D))
  have hh : K ∩ frontier D ⊆ Lᶜ := by
    intro x hx h
    exact hx.2.2 (by rw [H.op.interior_eq];exact hi h)
  obtain ⟨W,hw,hiw,hlw,_⟩ := exists_open_between_and_isCompact_closure hm hl.isClosed.isOpen_compl hh
  obtain ⟨β,hβ,_,hs,he⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    hl.isClosed.isOpen_compl isClosed_closure hlw
  obtain ⟨G,hg,h₀,hc,hg'⟩ := regular_motion H.limit.1 hm (fun _ hx => H.limit.2.2 _ hx.2)
  refine ⟨fun p => p.1 + β p.1 • (G p - p.1),contDiff_fst.add ((hβ.comp contDiff_fst).smul
    (hg.sub contDiff_fst)),fun x => by simp [h₀],?_,?_,?_⟩
  · simp only [add_sub_cancel_left]
    exact hc.isCompact.of_isClosed_subset (isClosed_tsupport _) (tsupport_smul_subset_right _ _)
  · intro x hx s
    have hz : β x = 0 := by
      by_contra hz
      exact (show x ∈ Lᶜ from hs ▸ (show x ∈ Function.support β from hz)) hx
    simp [hz]
  intro x hx
  filter_upwards [continuous_fst.continuousAt.eventually (hw.mem_nhds (hiw hx)),hg' _ hx] with p hp h
  rw [(he p.1).mp (subset_closure hp),one_smul,add_comm p.1,sub_add_cancel]
  exact h

theorem slide_matches (H : LocalWalls U D) (hk : IsCompact K)
    {L : Set (Euc d)} (hl : IsCompact L) (hi : L ⊆ D) :
    ∃ F : ℕ → Euc d → Euc d, (∀ j, ContDiff ℝ ∞ (F j)) ∧ Close F ∧
      (∀ j, ∀ x ∈ L, F j x = x) ∧
      ∀ᶠ j in atTop, ∀ x ∈ K, F j x ∈ D ↔ x ∈ U j := by
  obtain ⟨G,hg,h₀,hc,heq,hg'⟩ := protected_motion H hk hl hi
  refine ⟨slide H G,slide_smooth H G hg,slide_close H G hg h₀ hc,fun _ x hx => heq x hx _,all_on_compact hk ?_⟩
  intro x c hK hx
  by_cases hw : c ∈ frontier D
  · have ht := (adjustment_jets H hx 0).value
    filter_upwards [ht.eventually (hg' c ⟨hK,hw⟩)] with j hj
    change H.f (slide H G j (x j)) = H.f (x j) + (H.F j (x j) - H.f (x j)) at hj
    have hm (z) : z ∈ D ↔ 0 < H.f z := Set.ext_iff.mp H.limit.2.1 z
    rw [H.member,hm,hj,add_comm,sub_add_cancel]
  obtain ⟨r,hr,he⟩ := H.sides c hw
  have ht := (slide_jets H G hg h₀ hx 0).value
  filter_upwards [ht.eventually (local_const hw),he,hx.eventually (closedBall_mem_nhds c hr)]
    with j hj hl hm
  exact hj.trans (hl _ hm).symm

end Stacks.Micro
