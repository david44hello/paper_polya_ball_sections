-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.FlightFace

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

structure Generic (B : Mirrors d m) (Z : Set (Euc d)) (c w : Euc d) : Prop where
  unit : ‖w‖ = 1
  avoids : ∀ (u : List (Fin m)) (s : ℝ) (y v : Euc d), Flight B u c w s y v → y ∉ Z
  misses : ∀ (u : List (Fin m)) (s : ℝ), 0 < s → ∀ v : Euc d, ¬ Flight B u c w s c v

/-- A putative obstruction to continuing the trajectory, at an
interior start or just after a transverse reflection. -/
structure Blocked (P : ℕ → Body d M) (U : Set (Euc d)) (B : Mirrors d m)
    (c w : Euc d) (T : ℝ) where
  time : ℝ
  bound : time ≤ T
  pos : Euc d
  vel : Euc d
  word : List (Fin m)
  prior : Flight B word c w time pos vel
  starts : Enter U pos vel
  frame : ℕ → Place d
  state : State frame w pos vel
  fails : ¬ Travel P c w T time frame

namespace Blocked
variable (b : Blocked P U B c w T)
include b

theorem misses (hg : Generic B Z c w) {r : ℝ} (hr : 0 < r) :
    b.pos + r • b.vel ≠ c := by
  intro he
  have h := extend b.prior hr.le
  rw [he] at h
  exact hg.misses _ _ (add_pos_of_nonneg_of_pos b.prior.time_nonneg hr) _ h

theorem proper (hs : Scene P U Z B) (hg : Generic B Z c w) {r : ℝ} (hr : b.time < r)
    (hu : b.pos + (r-b.time) • b.vel ∈ U) :
    Proper P c w (straight b.frame b.time w) r :=
  b.state.proper (hs.thick _ hu) (b.misses hg (sub_pos.mpr hr))

theorem next (hs : Scene P U Z B) (hg : Generic B Z c w) :
    ∃ (b' : Blocked P U B c w T) (i : Fin m),
      b.time < b'.time ∧ b'.pos = b.pos + (b'.time-b.time) • b.vel ∧
      ⟪B.normal i,b'.pos⟫ = B.offset i ∧ ⟪B.normal i,b.vel⟫ ≠ 0 ∧
      b'.vel = B.reflect i b.vel := by
  have hout : ¬ ∀ r ∈ Ioc 0 (T-b.time), b.pos + r • b.vel ∈ U := by
    intro h
    exact b.fails (Travel.free fun t ht => b.proper hs hg ht.1
      (h _ ⟨sub_pos.mpr ht.1,by linarith [ht.2]⟩))
  obtain ⟨r,hr,hx,hh⟩ := b.starts.first hs.domain hout
  have hf := extend b.prior hr.1.le
  obtain ⟨l,i,hi⟩ := hs.regular _ hx (hg.avoids _ _ _ _ hf)
  have ho := hi.outward hr.1 hh
  have he : b.time + r - b.time = r := add_sub_cancel_left _ _
  have hstate := b.state.node b.time (b.time+r)
  rw [he] at hstate
  have hnext : ¬ Travel P c w T (b.time+r) (turn P i (node b.frame b.time w (b.time+r))) := by
    intro h
    refine b.fails (Travel.attach (by linarith [hr.1] : b.time < b.time+r)
      (fun t ht => b.proper hs hg ht.1 (hh _ ⟨sub_pos.mpr ht.1,by linarith [ht.2]⟩))
      hstate.1 (b.misses hg hr.1) hi.flat hi.fixed h)
  let b' : Blocked P U B c w T := ⟨b.time+r,by linarith [hr.2],_,_,_,
    reflect_end hf hi.hit,hi.enter ho,_,hi.turn_state hstate,hnext⟩
  exact ⟨b',l,lt_add_of_pos_right b.time hr.1,by simp [b'],
    hi.hit,ho.ne',rfl⟩

end Blocked
end Stacks.Packets
