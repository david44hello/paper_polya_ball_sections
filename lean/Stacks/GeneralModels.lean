-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.GeneralLimit
public import Stacks.SmoothLocalBounds

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Packets Stacks.Billiard Stacks.Polytope Metric
open scoped ContDiff
namespace Stacks.Short
variable {d : ℕ} {D : Set (Euc d)} {U : ℕ → Set (Euc d)} {q : ℕ → ℝ}
    {σ : ℝ} {P : ℕ → Problem d σ}

/-- A wave propagation property on smooth locally convergent domains.
The limiting table is arbitrary. No exclusion of closed or glancing
trajectories enters this statement. -/
def InteriorWaves (d : ℕ) :=
  ∀ (U : ℕ → Set (Euc d)) (D : Set (Euc d)), LocalWalls U D →
    ∀ (q : ℕ → ℝ) (T : ∀ j, Patch.Spectrum (U j) (q j)), ConnectionsExist T D

theorem LocalWalls.inside (H : LocalWalls U D) :
    ∀ x ∈ D, ∃ r : ℝ, 0 < r ∧ ∀ᶠ j in atTop, closedBall x r ⊆ U j := by
  intro x hx
  have he : x ∉ frontier D := by rw [H.op.frontier_eq];exact fun h => h.2 hx
  obtain ⟨r,hr,hs⟩ := H.sides x he
  exact ⟨r,hr,hs.mono fun _ hj _ hu => (hj _ hu).mpr hx⟩

theorem InteriorWaves.packets (h : InteriorWaves d) (hd : 2 ≤ d) :
    PacketPropagation d := by
  intro σ hs _ P _ hD H _ T
  obtain ⟨φ,y,b,hφ,hb,hy,hr⟩ := H.limit_units hs
  obtain ⟨W⟩ := H.local_walls y hφ hb hy hr hD
  refine ⟨φ,hφ,(h _ _ W _ (fun j => T (φ j))).separated _ hd (H.region_standard y hb) W.op |>.regular _ W.op W.inside ?_⟩
  filter_upwards [H.wall_null y hb] with x hx hw
  obtain ⟨r,hp,hu⟩ := H.local_sides hφ hb hy hr x hx
  exact ⟨r,hp,hu.mono fun _ hj _ hz hm => hw ((hj _ hz).mp hm)⟩

theorem general_models (hd : 2 ≤ d) (iv : LocalDirichlet d)
    (hp : LocalSlices d) (hm : FrozenLaw d) (hw : InteriorWaves d) :
    Stretch.ModelEstimates d :=
  packet_models hd iv (local_bounds hd hp hm) (hw.packets hd)

end Stacks.Short
