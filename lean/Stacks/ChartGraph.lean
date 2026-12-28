-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.HeightSign
public import Stacks.ChartReady

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Metric
open scoped ContDiff RealInnerProductSpace NNReal
namespace Stacks.Short
variable {d : ℕ} {f : Euc d → ℝ} {e x a : Euc d} {b m r : ℝ}


def Graph (D : Set (Euc d)) (a : Euc d) (s : ℝ) (n : ℕ) (C : ℝ) :=
  Disjoint (ball a s) (frontier D) ∨
  ∃ (e : Euc d) (φ : Euc d → ℝ), ‖e‖ = 1 ∧
    (∀ y ∈ ball (dropAxis e a) s, ContDiffAt ℝ ∞ φ y ∧
      ∀ i : ℕ, i ≤ n → ‖iteratedFDeriv ℝ i φ y‖ ≤ C) ∧
    ∀ x ∈ ball a s, x ∈ D ↔ φ (dropAxis e x) < ⟪e,x⟫

theorem graph_of_prepared {n : ℕ} {C : ℝ} {D : Set (Euc d)} (hr : 0 < r)
    (h : prepared D a r n C) : Graph D a (r/5) n C := by
  by_cases hx : Disjoint (ball a (r/5)) (frontier D)
  · exact .inl hx
  obtain ⟨x,hx,hw⟩ := Set.not_disjoint_iff.mp hx
  have hsub : ball a (r/5) ⊆ ball a (6*r) := ball_subset_ball (by linarith)
  rcases h with h|⟨e,g,he,hs,hg,hd,hm,hc⟩
  · exact False.elim (Set.disjoint_left.mp h (hsub hx) hw)
  have hs' : ball a (r/5) ⊆ g.source := hsub.trans hs.symm.le
  have hh := zero_height hg.continuous (fun z hz => (hc z hz).1) hw
    (g.open_source.mem_nhds (hs' hx))
  have heq : g x = dropAxis e x := by
    rw [← hd x,dropAxis,hh,zero_smul,sub_zero]
  have hnear : ball (dropAxis e a) (r/5) ⊆ g.target := by
    intro y hy
    apply hm x (ball_subset_ball (by linarith : r/5 ≤ 5*r) hx)
    rw [mem_closedBall,heq]
    have ha := (drop_close he x a).trans_lt (mem_ball.mp hx)
    linarith [mem_ball.mp hy,dist_triangle_right y (dropAxis e x) (dropAxis e a)]
  let L : Euc d →L[ℝ] ℝ := innerSL ℝ e
  have hl : ‖L‖ = 1 := ((InnerProductSpace.toDual ℝ _).norm_map e).trans he
  refine .inr ⟨e,L ∘ g.symm,he,?_,?_⟩
  · intro y hy
    have ht := hnear hy
    obtain ⟨_,_,hsym,hb⟩ := hc (g.symm y) (g.map_target ht)
    rw [g.right_inv ht] at hsym hb
    refine ⟨L.contDiff.contDiffAt.comp _ hsym,fun i hi => ?_⟩
    refine (L.norm_iteratedFDeriv_comp_left hsym (by simp : (i : WithTop ℕ∞) ≤ ∞)).trans ?_
    rw [hl,one_mul]
    exact (hb i hi).2
  intro z hz
  have ht := hnear (mem_ball.mpr ((drop_close he z a).trans_lt (mem_ball.mp hz)))
  exact (hc z (hs' hz)).1.trans (height_sign he hs hg hd (fun y hy => (hc y hy).2.1) (hs' hz) ht)

end Stacks.Short
