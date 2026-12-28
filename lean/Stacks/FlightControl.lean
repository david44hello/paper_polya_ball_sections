-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PacketRoute
public import Stacks.FlightDivide

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Stacks.Polytope Metric
open scoped RealInnerProductSpace
namespace Stacks.Packets
variable {d M : ℕ} {P : ℕ → Body d M} {c w : Euc d} {t T δ : ℝ}
    {F : ℕ → ℝ → Place d}

def Fits (P : ℕ → Body d M) (F : ℕ → ℝ → Place d) (t : ℝ) :=
  ∀ᶠ z : ℝ × ℝ in 𝓝 (0,t), ∀ᶠ j in atTop, closedBall (F j z.2).c z.1 ⊆ (P j).region

def Separated (c : Euc d) (F : ℕ → ℝ → Place d) (t : ℝ) :=
  ∀ᶠ z : ℝ × ℝ in 𝓝 (0,t), ∀ᶠ j in atTop, z.1 < dist (F j z.2).c c

def Moves (P : ℕ → Body d M) (w : Euc d) (F : ℕ → ℝ → Place d) (t : ℝ) :=
  ∀ᶠ z : (ℝ × ℝ) × ℝ in 𝓝 ((0,0),t), ∀ᶠ j in atTop,
    Passage (P j) z.1.1 w z.1.2 (F j z.2) (F j (z.2+z.1.2)) (F j (z.2-z.1.2))

/-- Away from the finite set of collisions there is room for the
whole packet at each node. The three-point law also holds at a hit,
where we can use an unfolded center on either side of the face. -/
structure Track (P : ℕ → Body d M) (c w : Euc d) (T : ℝ) (F : ℕ → ℝ → Place d) : Prop where
  origin : ∀ j, F j 0 = Place.base c
  lawful : ∀ t, |t| ≤ T → Moves P w F t
  separate : ∀ t, |t| ≤ T → t ≠ 0 → Separated c F t
  regular : ∃ E : Set ℝ, E.Finite ∧ 0 ∉ E ∧ ∀ t, |t| ≤ T → t ∉ E → Fits P F t

theorem Track.step (H : Track P c w T F) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ l : ℝ, |δ| < ε → |l| < ε → ∀ t : ℝ, |t| ≤ T →
      ∀ᶠ j in atTop, Passage (P j) δ w l (F j t) (F j (t+l)) (F j (t-l)) := by
  have h : ∀ᶠ z : ℝ × ℝ in 𝓝 (0,0), ∀ t ∈ Icc (-T) T, ∀ᶠ j in atTop,
      Passage (P j) z.1 w z.2 (F j t) (F j (t+z.2)) (F j (t-z.2)) :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => H.lawful t (abs_le.mpr ht)
  obtain ⟨ε,hε,hh⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨ε,hε,fun δ l hδ hl t ht => ?_⟩
  have hm : (δ,l) ∈ ball ((0,0) : ℝ × ℝ) ε := by
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    simpa only [Real.dist_eq,sub_zero] using And.intro hδ hl
  exact hh hm t (abs_le.mp ht)

theorem Separated.margin (H : Separated c F t) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x : ℝ, dist x t < ε → ∀ᶠ j in atTop, ε < dist (F j x).c c := by
  obtain ⟨ε,hε,h⟩ := Metric.mem_nhds_iff.mp H
  refine ⟨ε/2,half_pos hε,fun x hx => ?_⟩
  have hm : (ε/2,x) ∈ ball ((0,t) : ℝ × ℝ) ε := by
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    exact ⟨by simp [abs_of_pos hε,half_lt_self hε],hx.trans (half_lt_self hε)⟩
  exact h hm

theorem segment_index (N : ℕ) : {k : ℤ | k.natAbs ≤ N}.Finite := by
  refine (finite_Icc (-(N:ℤ)) (N:ℤ)).subset ?_
  intro k hk
  rw [mem_Icc]
  change k.natAbs ≤ N at hk
  omega

end Stacks.Packets
