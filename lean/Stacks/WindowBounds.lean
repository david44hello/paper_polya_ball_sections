-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.WindowJets

@[expose] public noncomputable section
open Drum Set Filter Topology Metric
open scoped ContDiff

namespace Stacks.Stretch.Atlas
variable {d : ℕ} {x : ℕ → Test d} {U : Domain d} (A : Atlas x U)

theorem bound_jets (n : ℕ) (R : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ j in atTop, ∀ z : Euc d, ‖z‖ ≤ R →
      ‖iteratedFDeriv ℝ n (A.grid j).data.f z‖ ≤ C := by
  by_contra! hn
  have h (j t : ℕ) : ∃ l, t < l ∧ ∃ z : Euc d, ‖z‖ ≤ R ∧
      (j:ℝ)+1 < ‖iteratedFDeriv ℝ n (A.grid l).data.f z‖ := by
    obtain ⟨l,hl,ht⟩ := ((hn (j+1) (by positivity)).and_eventually (eventually_gt_atTop t)).exists
    exact ⟨l,ht,hl⟩
  choose g hg v hv hh using h
  let φ : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) (g 0 0) (fun j l => g (j+1) l)
  have hφ : StrictMono φ := strictMono_nat_of_lt_succ fun n => hg (n+1) _
  have he (j : ℕ) : ∃ z ∈ closedBall (0 : Euc d) R,
      (j:ℝ)+1 < ‖iteratedFDeriv ℝ n (A.grid (φ j)).data.f z‖ := by
    simp only [mem_closedBall,dist_zero_right]
    cases j with
    | zero => exact ⟨_,hv 0 0,hh 0 0⟩
    | succ m => exact ⟨_,hv (m+1) (φ m),hh (m+1) (φ m)⟩
  choose z hz hlarge using he
  obtain ⟨a,_,ψ,hψ,ha⟩ := (isCompact_closedBall _ _).tendsto_subseq hz
  have ht := (Jets.transported (A.comp (hφ.comp hψ)) ha n).norm
  let B := ‖iteratedFDeriv ℝ n A.f a‖
  have hl : Tendsto (fun i => (ψ i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hψ.tendsto_atTop
  obtain ⟨i,hi,hi'⟩ := ((ht.eventually_lt_const (lt_add_one B)).and
    (hl.eventually_ge_atTop B)).exists
  exact ((hlarge (ψ i)).trans hi).not_ge (add_le_add hi' le_rfl)

/-- A center in physical space maps into a common bounded set,
independently of the largest singular value. -/
theorem centers_bounded :
    ∃ B : ℝ, 0 < B ∧ ∀ j (i : Fin (A.P j).n), ‖(x j).A.symm ((A.P j).center i)‖ ≤ B := by
  obtain ⟨r,hr,hR⟩ := A.limit.smooth.1.2.1.closure.subset_ball_lt 0 0
  refine ⟨r+1,by positivity,fun j i => ?_⟩
  have hm : (x j).A.symm ((A.P j).center i) ∈ closure (x j).U :=
    Grid.pulled ((A.grid j).frame.net.mem i)
  have he := (A.motion j).movement (hR.trans Metric.ball_subset_closedBall) hm
  rwa [Metric.mem_closedBall,dist_zero_right] at he

theorem uniform (n : ℕ) (R : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ j in atTop, ∀ i : Fin (A.P j).n, ∀ z : Euc d, ‖z‖ ≤ R →
      ‖iteratedFDeriv ℝ n (A.grid j).data.f
        ((x j).A.symm ((A.P j).center i) + (x j).reverseMap z)‖ ≤ C := by
  obtain ⟨B,_,hb⟩ := A.centers_bounded
  obtain ⟨C,hc,h⟩ := A.bound_jets n (B+R)
  refine ⟨C,hc,?_⟩
  filter_upwards [h] with j hj
  intro i z hz
  apply hj
  refine (norm_add_le _ _).trans (add_le_add (hb j i) ?_)
  have he := (x j).reverseMap.le_opNorm z
  rw [(x j).reverse_norm,one_mul] at he
  exact he.trans hz

end Stacks.Stretch.Atlas
