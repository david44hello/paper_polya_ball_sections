-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.FlightLocal

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Stacks.Polytope Metric
open scoped RealInnerProductSpace
namespace Stacks.Packets
variable {d M : ℕ} {P : ℕ → Body d M} {c w : Euc d} {t T δ : ℝ}
    {F : ℕ → ℝ → Place d}

variable {Y : ℕ → Place d} {x u : Euc d} {i : ∀ j, Fin (P j).n}

def straight (Y : ℕ → Place d) (t : ℝ) (w : Euc d) (j : ℕ) (s : ℝ) :=
  (Y j).drift w (s-t)

def Fold (P : ℕ → Body d M) (i : ∀ j, Fin (P j).n) (w : Euc d)
    (Y : ℕ → Place d) (t : ℝ) (F : ℕ → ℝ → Place d) :=
  ∀ᶠ s in 𝓝 t, ∀ᶠ j in atTop, Branch (P j) (i j) (straight Y t w j s) (F j s)

theorem Fold.moves (H : Fold P i w Y t F) (h : FlatAt P x i)
    (hx : Approaches F t x) : Moves P w F t := by
  obtain ⟨r,hr,hd⟩ := h
  have h₁ : ∀ᶠ z : (ℝ × ℝ) × ℝ in 𝓝 ((0,0),t), z.1.1 < r/12 :=
    (continuous_fst.comp continuous_fst).continuousAt.tendsto.eventually_lt_const (by
      change 0 < r / 12; positivity)
  have h₂ : ∀ᶠ z : (ℝ × ℝ) × ℝ in 𝓝 ((0,0),t), Real.sqrt d * |z.1.2| < r/12/4 :=
    (show Continuous (fun z : (ℝ × ℝ) × ℝ => Real.sqrt d * |z.1.2|) from by
      fun_prop).continuousAt.tendsto.eventually_lt_const (by simp; positivity)
  filter_upwards [h₁,h₂,three_times H,
    continuous_snd.continuousAt.tendsto.eventually (hx _ (half_pos hr))] with z ha hb hh hm
  filter_upwards [hh.1,hh.2.1,hh.2.2,hm,hd] with j hj hp hn hc hg
  refine ⟨i j,r/12,by positivity,ha.le,hb,fun y hy => hg y ?_,?_,?_⟩
  · exact mem_ball.mpr (by linarith [mem_ball.mp hy,dist_triangle y (F j z.2).c x])
  · unfold straight at hp
    rw [show z.2 + z.1.2 - t = z.2 - t + z.1.2 by ring] at hp
    exact Place.turn_branch (Y j) _ _ hj hp
  unfold straight at hn
  rw [show z.2 - z.1.2 - t = z.2 - t + -z.1.2 by ring] at hn
  exact Place.turn_branch (Y j) _ _ hj hn

theorem drift_approaches (h : Tendsto (fun j => (Y j).c) atTop (𝓝 x))
    (w : Euc d) (t : ℝ) : Approaches (straight Y t w) t x := by
  intro ε he
  have hl := (show Continuous (fun s : ℝ => |s-t| * ‖w‖) from by fun_prop).tendsto t
  simp only [sub_self,abs_zero,zero_mul] at hl
  filter_upwards [hl.eventually_lt_const (half_pos he)] with s hs
  filter_upwards [Metric.tendsto_nhds.mp h _ (half_pos he)] with j hj
  have hd : dist (straight Y t w j s).c (Y j).c = |s-t| * ‖w‖ := by
    simp [straight,Place.drift,dist_eq_norm,norm_smul]
  exact (dist_triangle _ (Y j).c _).trans_lt (by linarith)

theorem Fold.approaches (H : Fold P i w Y t F)
    (h : Tendsto (fun j => (Y j).c) atTop (𝓝 x))
    (hi : Tendsto (fun j => (P j).image (i j) x) atTop (𝓝 x)) :
    Approaches F t x := by
  intro ε he
  filter_upwards [H,drift_approaches h w t _ (half_pos he)] with s hs hm
  filter_upwards [hs,hm,Metric.tendsto_nhds.mp hi _ (half_pos he)] with j hj hx hh
  rcases hj with hj|hj
  · rw [hj];exact hx.trans (half_lt_self he)
  rw [hj]
  change dist ((P j).image (i j) (straight Y t w j s).c) x < ε
  refine (dist_triangle _ ((P j).image (i j) x) _).trans_lt ?_
  rw [((P j).image_isometry _).dist_eq]
  linarith

theorem straight_moves (h : Tendsto (fun j => (Y j).c) atTop (𝓝 x)) (hx : Thick P x)
    (w : Euc d) (t : ℝ) : Moves P w (straight Y t w) t := by
  let i := fun j => (⟨0,(P j).npos⟩ : Fin (P j).n)
  have hf : Fold P i w Y t (straight Y t w) := .of_forall fun _ => .of_forall fun _ => Or.inl rfl
  exact hf.moves (hx.flat i) (drift_approaches h w t)

end Stacks.Packets
