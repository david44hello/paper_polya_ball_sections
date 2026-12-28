-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.MicroOrbit
public import Stacks.MicroDense

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Packets Stacks.Billiard Metric
open scoped ContDiff RealInnerProductSpace FourierTransform
namespace Stacks.Micro
variable {d : ℕ} {E : Set (Euc d)} {r : ℝ}

variable {X V : ℝ → Euc d} {B : Set ℝ} {s t : ℝ}
namespace Orbit
variable (h : Orbit E B X V) (ho : IsOpen E)
include h ho

theorem inside (hs : X s ∈ E) : s ∉ B :=
  fun hb => (h.broken _ hb).1.2 (by rw [ho.interior_eq];exact hs)

theorem after (hs : s ∈ B) : ∀ᶠ u in 𝓝[>] s, u ∉ B :=
  (((h.broken _ hs).2.1).filter_mono (nhdsGT_le_nhdsNE s)).mono fun _ hu => h.inside ho hu

theorem filled (hs : s ∉ B) :
    HasDerivAt X (V s) s ∧
    ∃ a, HasDerivAt V a s ∧
      (a = 0 ∨ (X s ∈ frontier E ∧ ∃ n : Euc d, Conormal E (X s) n ∧ ∃ c : ℝ, a = c • n)) := by
  obtain ⟨hx,⟨a,hv,ha⟩,_⟩ := h.regular s hs
  refine ⟨fill_derivative hx hs ?_,a,fill_derivative hv hs ?_,ha⟩
  · exact fun t ht => ⟨h.after ho ht,h.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩
  exact fun t ht => ⟨h.after ho ht,(h.broken t ht).2.2.2.1⟩

theorem interior_eq (hs : X s ∈ E) :
    HasDerivAt X (V s) s ∧ HasDerivAt V 0 s := by
  obtain ⟨hx,a,hv,ha⟩ := h.filled ho (h.inside ho hs)
  rcases ha with rfl|⟨he,_⟩
  · exact ⟨hx,hv⟩
  exact (he.2 (by rw [ho.interior_eq]; exact hs)).elim

theorem before_hit (hs : s ∈ B) :
    ∃ u : Euc d, (∀ᶠ z in 𝓝[<] s, X z = X s + (z-s) • u ∧ V z = u) ∧
      ∀ n, Conormal E (X s) n → V s = reflected n u := by
  obtain ⟨_,hi,_,_,u,hu,he⟩ := h.broken _ hs
  refine ⟨u,straight_left h.continuous.continuousAt hu ?_,he⟩
  exact (hi.filter_mono (nhdsLT_le_nhdsNE s)).mono fun _ h' => h.interior_eq ho h'

theorem after_hit (hs : s ∈ B) :
    ∀ᶠ z in 𝓝[>] s, X z = X s + (z-s) • V s ∧ V z = V s := by
  obtain ⟨_,hi,_,hv,_⟩ := h.broken _ hs
  refine straight_right h.continuous.continuousAt hv ?_
  exact (hi.filter_mono (nhdsGT_le_nhdsNE s)).mono fun _ h' => h.interior_eq ho h'

theorem near_interior (hs : X s ∈ E) :
    ∀ᶠ z in 𝓝 s, X z = X s + (z-s) • V s ∧ V z = V s := by
  have hd : ∀ᶠ u in 𝓝 s, HasDerivAt X (V u) u ∧ HasDerivAt V 0 u :=
    (h.continuous.continuousAt.eventually (ho.mem_nhds hs)).mono fun _ hu => h.interior_eq ho hu
  have hv := (h.interior_eq ho hs).2.continuousAt.tendsto
  have hl := straight_left h.continuous.continuousAt (hv.mono_left nhdsWithin_le_nhds)
    (hd.filter_mono nhdsWithin_le_nhds)
  have hr := straight_right h.continuous.continuousAt (hv.mono_left nhdsWithin_le_nhds)
    (hd.filter_mono nhdsWithin_le_nhds)
  filter_upwards [eventually_nhdsWithin_iff.mp hl,eventually_nhdsWithin_iff.mp hr] with z hz he
  rcases lt_trichotomy z s with hu|rfl|hu
  · exact hz hu
  · simp
  exact he hu

end Orbit
end Stacks.Micro
