-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.FlightPanel
public import Stacks.PacketAverage

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Stacks.Polytope Metric
open scoped RealInnerProductSpace
namespace Stacks.Packets
variable {d M : ℕ} {P : ℕ → Body d M} {c w : Euc d} {t T δ : ℝ}
    {F : ℕ → ℝ → Place d}

variable {Y : ℕ → Place d} {x u : Euc d} {i : ∀ j, Fin (P j).n}

variable {s : ℝ} {G : ℕ → ℝ → Place d}

variable {m : ℕ} {B : Mirrors d m} {U Z : Set (Euc d)} {l : Fin m}

variable {W : Planes d M} {D : Directions d M} {L : Stacks.Bounded.Op d}
    {a : Euc d} {r : ℝ}

structure Moving (P : ℕ → Body d M) (W : Planes d M) (D : Directions d M)
    (a : Euc d) (L : Stacks.Bounded.Op d) (r : ℝ) where
  walls : ℕ → Planes d M
  pairs : ℕ → Directions d M
  center : ℕ → Euc d
  map : ℕ → Stacks.Bounded.Op d
  size : ℕ → ℝ
  index : ∀ n, Fin M → Fin (P n).n
  bound : ∀ n, ‖walls n‖ ≤ 1
  meets : ∀ n, Meets (walls n) (pairs n)
  hw : Tendsto walls atTop (𝓝 W)
  hd : Tendsto pairs atTop (𝓝 D)
  hc : Tendsto center atTop (𝓝 a)
  hm : Tendsto map atTop (𝓝 L)
  hs : Tendsto size atTop (𝓝 r)
  room : ∀ n y, y ∈ (P n).region ↔ chartMap (center n) (map n) (size n) y ∈ cell (walls n)
  side : ∀ n l y, 0 < (P n).gap (index n l) y ↔
    ⟪walls n l,chartMap (center n) (map n) (size n) y⟫ < 1
  norm : ∀ n l, (P n).normal (index n l) =
    ‖projected (map n) (walls n l) (size n)‖⁻¹ • projected (map n) (walls n l) (size n)
  shift : ∀ n l, (P n).offset (index n l) =
    (1 - ⟪walls n l,center n⟫) / ‖projected (map n) (walls n l) (size n)‖

namespace Moving
variable (H : Moving P W D a L r)

def point (n : ℕ) := chartMap (H.center n) (H.map n) (H.size n)

theorem point_limit (x : Euc d) :
    Tendsto (fun p : ℕ × Euc d => H.point p.1 p.2) (atTop ×ˢ 𝓝 x) (𝓝 (chartMap a L r x)) := by
  have h : Continuous (fun p : Stacks.Bounded.Op d × Euc d => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  exact (H.hc.comp tendsto_fst).add ((h.tendsto _).comp
    ((H.hm.comp tendsto_fst).prodMk_nhds ((H.hs.comp tendsto_fst).smul tendsto_snd)))

theorem paired_limit (x : Euc d) (i : Fin M) :
    Tendsto (fun p : ℕ × Euc d => ⟪H.walls p.1 i,H.point p.1 p.2⟫) (atTop ×ˢ 𝓝 x)
      (𝓝 ⟪W i,chartMap a L r x⟫) :=
  ((tendsto_pi_nhds.mp H.hw i).comp tendsto_fst).inner (H.point_limit x)

theorem uniform_ball {A : ℕ → Euc d → Prop}
    (h : ∀ᶠ p : ℕ × Euc d in atTop ×ˢ 𝓝 x, A p.1 p.2) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ j in atTop, ∀ z ∈ closedBall x ρ, A j z := by
  obtain ⟨u,hu,v,hv,he⟩ := mem_prod_iff.mp h
  obtain ⟨ρ,hρ,hb⟩ := Metric.mem_nhds_iff.mp hv
  refine ⟨ρ/2,half_pos hρ,?_⟩
  filter_upwards [hu] with j hj z hz
  exact he (show (j,z) ∈ u ×ˢ v from ⟨hj,hb (closedBall_subset_ball (half_lt_self hρ) hz)⟩)

include H in
theorem thick (hx : x ∈ interiorTable W a L r) : Thick P x := by
  apply uniform_ball (A := fun j z => z ∈ (P j).region)
  have h : ∀ᶠ p : ℕ × Euc d in atTop ×ˢ 𝓝 x,
      ∀ i, ⟪H.walls p.1 i,H.point p.1 p.2⟫ < 1 :=
    eventually_all.mpr fun i => (H.paired_limit x i).eventually_lt_const (hx i)
  exact h.mono fun p hp => (H.room _ _).mpr hp

include H in
theorem exterior {i : Fin M} (hx : 1 < ⟪W i,chartMap a L r x⟫) : Exterior P x := by
  refine uniform_ball (A := fun j z => z ∈ (P j).regionᶜ) ?_
  filter_upwards [(H.paired_limit x i).eventually_const_lt hx] with p hp hh
  exact hp.not_ge (((H.room _ _).mp hh i).le)

end Moving
end Stacks.Packets
