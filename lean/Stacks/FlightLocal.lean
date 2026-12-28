-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.FlightFrames

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Stacks.Polytope Metric
open scoped RealInnerProductSpace
namespace Stacks.Packets
variable {d M : ℕ} {P : ℕ → Body d M} {c w : Euc d} {t T δ : ℝ}
    {F : ℕ → ℝ → Place d}

variable {G : ℕ → ℝ → Place d} {x : Euc d} {i : ∀ j, Fin (P j).n}

def Approaches (F : ℕ → ℝ → Place d) (t : ℝ) (x : Euc d) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ s in 𝓝 t, ∀ᶠ j in atTop, dist (F j s).c x < ε

def FlatAt (P : ℕ → Body d M) (x : Euc d) (i : ∀ j, Fin (P j).n) :=
  ∃ r : ℝ, 0 < r ∧ ∀ᶠ j in atTop, ∀ z ∈ ball x r, z ∈ (P j).region ↔ 0 < (P j).gap (i j) z

def Thick (P : ℕ → Body d M) (x : Euc d) :=
  ∃ r : ℝ, 0 < r ∧ ∀ᶠ j in atTop, closedBall x r ⊆ (P j).region

def Near (F G : ℕ → ℝ → Place d) (t : ℝ) :=
  ∀ᶠ s in 𝓝 t, ∀ j, F j s = G j s

theorem Approaches.away (H : Approaches F t x) (hx : x ≠ c) : Separated c F t := by
  have hp := half_pos (dist_pos.mpr hx)
  have h₁ : ∀ᶠ z : ℝ × ℝ in 𝓝 (0,t), z.1 < dist x c / 2 :=
    continuous_fst.continuousAt.tendsto.eventually_lt_const hp
  filter_upwards [h₁,continuous_snd.continuousAt.tendsto.eventually (H _ hp)] with z hz h
  filter_upwards [h] with j hj
  linarith [dist_triangle x (F j z.2).c c,dist_comm x (F j z.2).c]

theorem Approaches.fits (H : Approaches F t x) (hx : Thick P x) : Fits P F t := by
  obtain ⟨r,hr,hd⟩ := hx
  have h₁ : ∀ᶠ z : ℝ × ℝ in 𝓝 (0,t), z.1 < r / 2 :=
    continuous_fst.continuousAt.tendsto.eventually_lt_const (half_pos hr)
  filter_upwards [h₁,continuous_snd.continuousAt.tendsto.eventually (H _ (half_pos hr))]
    with z hz h
  filter_upwards [h,hd] with j hj hu y hy
  exact hu (mem_closedBall.mpr (by linarith [mem_closedBall.mp hy,dist_triangle y (F j z.2).c x]))

theorem Thick.flat (H : Thick P x) (i : ∀ j, Fin (P j).n) : FlatAt P x i := by
  obtain ⟨r,hr,h⟩ := H
  refine ⟨r,hr,h.mono fun j hj z hz => ?_⟩
  have hu := hj (ball_subset_closedBall hz)
  exact iff_of_true hu ((P j).mem_region.mp hu (i j))

theorem three_times {A : ℝ → Prop} (H : ∀ᶠ s in 𝓝 t, A s) :
    ∀ᶠ z : (ℝ × ℝ) × ℝ in 𝓝 ((0,0),t), A z.2 ∧ A (z.2+z.1.2) ∧ A (z.2-z.1.2) := by
  have hp : Continuous (fun z : (ℝ × ℝ) × ℝ => z.2 + z.1.2) := by fun_prop
  have hn : Continuous (fun z : (ℝ × ℝ) × ℝ => z.2 - z.1.2) := by fun_prop
  have h₁ := hp.tendsto ((0,0),t)
  have h₂ := hn.tendsto ((0,0),t)
  simp only [add_zero,sub_zero] at h₁ h₂
  exact (continuous_snd.continuousAt.tendsto.eventually H).and
    ((h₁.eventually H).and (h₂.eventually H))

theorem Near.moves (H : Near F G t) (hg : Moves P w G t) : Moves P w F t := by
  filter_upwards [three_times H,hg] with z hz h
  filter_upwards [h] with j hj
  rwa [hz.1,hz.2.1,hz.2.2]

theorem Near.fits (H : Near F G t) (hg : Fits P G t) : Fits P F t := by
  filter_upwards [hg,continuous_snd.continuousAt.tendsto.eventually H] with z h hz
  filter_upwards [h] with j hj
  rwa [hz]

theorem Near.away (H : Near F G t) (hg : Separated c G t) : Separated c F t := by
  filter_upwards [hg,continuous_snd.continuousAt.tendsto.eventually H] with z h hz
  filter_upwards [h] with j hj
  rwa [hz]

end Stacks.Packets
