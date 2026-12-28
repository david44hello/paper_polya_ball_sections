-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.FlightBoth
public import Stacks.FlightObstruction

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

theorem Scene.continueAll (H : Scene P U Z B) (h : Generic B Z c w)
    (b : Blocked P U B c w T) : False := by
  choose f l hf using fun b : Blocked P U B c w T => b.next H h
  let a : ℕ → Blocked P U B c w T := fun n => f^[n] b
  have he (n : ℕ) : a (n+1) = f (a n) := Function.iterate_succ_apply' f n b
  have ht : StrictMono (fun n => (a n).time) :=
    strictMono_nat_of_lt_succ fun n => by rw [he];exact (hf (a n)).1
  have hh := B.tendsto_atTop_of_transverse (i := fun n => l (a n)) (x := fun n => (a n).pos)
    (v := fun n => (a n).vel) ht (fun n => (a n).prior.speed.trans h.unit)
    (fun n => by rw [he];exact (hf (a n)).2.1)
    (fun n => by rw [he];exact (hf (a n)).2.2.1)
    (fun n => (hf (a n)).2.2.2.1)
    (fun n => by rw [he];exact (hf (a n)).2.2.2.2)
  obtain ⟨n,hn⟩ := (hh.eventually_gt_atTop T).exists
  exact hn.not_ge (a n).bound

theorem Scene.travel (H : Scene P U Z B) (hc : c ∈ U) (h : Generic B Z c w)
    (ht : 0 ≤ T) : Travel P c w T 0 (initial c) := by
  by_contra hn
  refine H.continueAll h (T := T) ⟨0,ht,c,w,[],?_,inside_enter H.domain hc w,
    initial c,⟨tendsto_const_nhds,tendsto_const_nhds⟩,hn⟩
  simpa using (Flight.free (P := B) (x := c) (v := w) (t := 0) le_rfl)

theorem Thick.interval (h : Thick P c) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ j in atTop, closedBall c (A+Real.sqrt d*A) ⊆ (P j).region := by
  obtain ⟨r,hr,h⟩ := h
  refine ⟨r/(1+Real.sqrt d),by positivity,?_⟩
  rw [← one_add_mul,mul_div_cancel₀ _ (by positivity)]
  exact h

theorem Scene.route (H : Scene P U Z B) (hc : c ∈ U)
    (hp : Generic B Z c w) (hn : Generic B Z c (-w)) (a : ℝ) :
    ∃ δ, Route P c w δ a := by
  have hi := H.thick _ hc
  obtain ⟨A,hA,hb⟩ := hi.interval
  let T := 2*Real.pi*|a|+1
  have ht : 0 ≤ T := by unfold T;positivity
  obtain ⟨F,hF⟩ := Travel.both hi (H.travel hc hp ht) (H.travel hc hn ht)
  exact hF.route (lt_add_one _) hA hb

end Stacks.Packets
