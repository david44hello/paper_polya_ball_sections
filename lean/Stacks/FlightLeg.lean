-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.FlightLine

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Stacks.Polytope Metric
open scoped RealInnerProductSpace
namespace Stacks.Packets
variable {d M : ℕ} {P : ℕ → Body d M} {c w : Euc d} {t T δ : ℝ}
    {F : ℕ → ℝ → Place d}

variable {Y : ℕ → Place d} {x u : Euc d} {i : ∀ j, Fin (P j).n}

variable {s : ℝ} {G : ℕ → ℝ → Place d}

def Travel (P : ℕ → Body d M) (c w : Euc d) (T s : ℝ) (Y : ℕ → Place d) :=
  ∃ (F : ℕ → ℝ → Place d) (E : Set ℝ), E.Finite ∧
    Near F (straight Y s w) s ∧
    ∀ t ∈ Ioc s T, Moves P w F t ∧ Separated c F t ∧ (t ∉ E → Fits P F t)

def State (Y : ℕ → Place d) (w x u : Euc d) :=
  Tendsto (fun j => (Y j).c) atTop (𝓝 x) ∧
  Tendsto (fun j => (Y j).A.symm w) atTop (𝓝 u)

def node (Y : ℕ → Place d) (s : ℝ) (w : Euc d) (t : ℝ) (j : ℕ) := straight Y s w j t

theorem State.node (H : State Y w x u) (s t : ℝ) :
    State (Packets.node Y s w t) w (x + (t-s) • u) u :=
  ⟨H.1.add (tendsto_const_nhds.smul H.2),H.2⟩

theorem straight_again (Y : ℕ → Place d) (w : Euc d) (s t : ℝ) :
    straight Y s w = straight (node Y s w t) t w := by
  funext j r
  unfold node straight
  rw [Place.drift_add,show t-s+(r-t) = r-s by ring]

def Proper (P : ℕ → Body d M) (c w : Euc d) (F : ℕ → ℝ → Place d) (t : ℝ) :=
  Moves P w F t ∧ Separated c F t ∧ Fits P F t

theorem State.proper (H : State Y w x u)
    (h : Thick P (x + (t-s) • u)) (hn : x + (t-s) • u ≠ c) :
    Proper P c w (straight Y s w) t := by
  rw [straight_again Y w s t]
  have hm := (H.node s t).1
  have hx := drift_approaches hm w t
  exact ⟨straight_moves hm h w t,hx.away hn,hx.fits h⟩

theorem Travel.free (h : ∀ t ∈ Ioc s T, Proper P c w (straight Y s w) t) :
    Travel P c w T s Y :=
  ⟨_,∅,finite_empty,.of_forall fun _ _ => rfl,fun t ht =>
    ⟨(h t ht).1,(h t ht).2.1,fun _ => (h t ht).2.2⟩⟩

def turn (P : ℕ → Body d M) (i : ∀ j, Fin (P j).n) (Y : ℕ → Place d) (j : ℕ) :=
  (Y j).turnAt (P j) (i j)

def connect (F G : ℕ → ℝ → Place d) (t : ℝ) (j : ℕ) (r : ℝ) :=
  if r ≤ t then F j r else G j r

theorem connect_left (h : s < t) (F G : ℕ → ℝ → Place d) :
    Near (connect F G t) F s := by
  filter_upwards [gt_mem_nhds h] with r hr j
  exact ite_eq_left (le_of_lt hr)

theorem connect_right (h : t < s) (F G : ℕ → ℝ → Place d) :
    Near (connect F G t) G s := by
  filter_upwards [lt_mem_nhds h] with r hr j
  exact ite_eq_right (not_le.mpr hr)

theorem connect_fold (h : Near G (straight (turn P i (node Y s w t)) t w) t) :
    Fold P i w (node Y s w t) t (connect (straight Y s w) G t) := by
  filter_upwards [h] with r hr
  refine .of_forall fun j => ?_
  unfold connect
  split
  · exact Or.inl (congrFun (congrFun (straight_again Y w s t) j) r)
  right
  rw [hr]
  exact Place.turn_drift _ _ _ _ _

theorem Travel.attach (ht : s < t)
    (h : ∀ r ∈ Ioo s t, Proper P c w (straight Y s w) r)
    {z : Euc d} (hc : Tendsto (fun j => (node Y s w t j).c) atTop (𝓝 z))
    (hn : z ≠ c) (ha : FlatAt P z i)
    (hi : Tendsto (fun j => (P j).image (i j) z) atTop (𝓝 z))
    (hg : Travel P c w T t (turn P i (node Y s w t))) :
    Travel P c w T s Y := by
  obtain ⟨G,E,hE,hG,hg⟩ := hg
  let L := straight Y s w
  refine ⟨connect L G t,insert t E,hE.insert _,connect_left ht L G,fun r hr => ?_⟩
  rcases lt_trichotomy r t with hl|rfl|hl
  · obtain ⟨hm,hh,hf⟩ := h r ⟨hr.1,hl⟩
    have he := connect_left hl L G
    exact ⟨he.moves hm,he.away hh,fun _ => he.fits hf⟩
  · have he := connect_fold hG
    have hx := he.approaches hc hi
    exact ⟨he.moves ha hx,hx.away hn,fun h => (h (mem_insert _ _)).elim⟩
  obtain ⟨hm,hh,hf⟩ := hg r ⟨hl,hr.2⟩
  have he := connect_right hl L G
  exact ⟨he.moves hm,he.away hh,fun h => he.fits (hf fun hx => h (mem_insert_of_mem _ hx))⟩

end Stacks.Packets
