-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.FlightTrack
public import Stacks.FlightLeg

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Stacks.Polytope Metric
open scoped RealInnerProductSpace
namespace Stacks.Packets
variable {d M : ℕ} {P : ℕ → Body d M} {c w : Euc d} {t T δ : ℝ}
    {F : ℕ → ℝ → Place d}

variable {Y : ℕ → Place d} {x u : Euc d} {i : ∀ j, Fin (P j).n}

variable {s : ℝ} {G : ℕ → ℝ → Place d}

def backward (F : ℕ → ℝ → Place d) (j : ℕ) (t : ℝ) := F j (-t)

theorem backward_moves (h : Moves P (-w) F (-t)) : Moves P w (backward F) t := by
  have hc : Continuous (fun z : (ℝ × ℝ) × ℝ => ((z.1.1,-z.1.2),-z.2)) := by fun_prop
  have ht := hc.tendsto ((0,0),t)
  simp only [neg_zero] at ht
  filter_upwards [ht.eventually h] with z hz
  filter_upwards [hz] with j hj
  obtain ⟨i,r,hr,h₁,h₂,h₃,h₄,h₅⟩ := hj
  refine ⟨i,r,hr,h₁,by simpa using h₂,h₃,?_,?_⟩
  · rw [Place.drift_reverse,← neg_add] at h₄
    exact h₄
  rw [Place.drift_reverse,show -z.2 - -z.1.2 = -(z.2-z.1.2) by abel] at h₅
  exact h₅

theorem reverse_time {A : ℝ × ℝ → Prop} (h : ∀ᶠ z in 𝓝 (0,-t), A z) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 (0,t), A (z.1,-z.2) :=
  (show Continuous (fun z : ℝ × ℝ => (z.1,-z.2)) from by fun_prop).continuousAt.tendsto.eventually h

def initial (c : Euc d) (_j : ℕ) := Place.base c

theorem join_zero (hp : Near F (straight (initial c) 0 w) 0)
    (hn : Near G (straight (initial c) 0 (-w)) 0) :
    Near (connect (backward G) F 0) (straight (initial c) 0 w) 0 := by
  have hh := (continuous_neg.tendsto (0:ℝ))
  rw [neg_zero] at hh
  filter_upwards [hp,hh.eventually hn] with r hr h j
  unfold connect
  split
  · simp only [backward,h,straight,sub_zero,Place.drift_reverse]
  exact hr j

theorem Travel.both (hc : Thick P c)
    (hp : Travel P c w T 0 (initial c)) (hn : Travel P c (-w) T 0 (initial c)) :
    ∃ F, Track P c w T F := by
  obtain ⟨F,E,hE,hf,hp⟩ := hp
  obtain ⟨G,D,hD,hg,hn⟩ := hn
  let L := connect (backward G) F 0
  let K := (E ∪ Neg.neg '' D) \ {0}
  have hK : K.Finite := (hE.union (hD.image _)).sdiff
  have he := join_zero hf hg
  have hz : Tendsto (fun j => (initial c j).c) atTop (𝓝 c) := tendsto_const_nhds
  have aux (r) (hr : |r| ≤ T) :
      Moves P w L r ∧ (r ≠ 0 → Separated c L r) ∧ (r ∉ K → Fits P L r) := by
    rcases lt_trichotomy r 0 with h|rfl|h
    · obtain ⟨hm,ha,hs⟩ := hn (-r) ⟨neg_pos.mpr h,by rwa [abs_of_neg h] at hr⟩
      have hu := connect_left h (backward G) F
      refine ⟨hu.moves (backward_moves hm),fun _ => hu.away (reverse_time ha),fun hk =>
        hu.fits (reverse_time (hs ?_))⟩
      exact fun hd => hk ⟨Or.inr ⟨-r,hd,neg_neg r⟩,h.ne⟩
    · exact ⟨he.moves (straight_moves hz hc _ _),fun hh => (hh rfl).elim,
        fun _ => he.fits ((drift_approaches hz _ _).fits hc)⟩
    obtain ⟨hm,ha,hs⟩ := hp r ⟨h,by rwa [abs_of_pos h] at hr⟩
    have hu := connect_right h (backward G) F
    exact ⟨hu.moves hm,fun _ => hu.away ha,fun hk => hu.fits (hs fun hd =>
      hk ⟨Or.inl hd,h.ne'⟩)⟩
  refine ⟨L,fun j => ?_,fun r hr => (aux r hr).1,fun r hr => (aux r hr).2.1,K,hK,
    fun h => h.2 rfl, fun r hr => (aux r hr).2.2⟩
  exact (he.self_of_nhds j).trans (by simp [straight,initial,Place.drift_zero])

end Stacks.Packets
