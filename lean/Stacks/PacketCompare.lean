-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PacketMirror
public import Stacks.PacketRayWeight

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Edges Stacks.Packets Metric Stacks.Edges.Band
open scoped RealInnerProductSpace
namespace Stacks.Polytope.Sample
open Window
variable {d M : ℕ} {P : ℕ → Body (d+1) M} {k R : ℕ → ℝ}
    {Q : ∀ j, Sample (P j) (k j) (R j)} {i : ∀ j, Fin (Q j).net.n}
    (A : ∀ j, (Q j).Window (i j)) {f : ℝ → ℝ} {a b : ℝ}

open Stacks.Slabs Stacks.WallCos

theorem reference_limit (hQ : Tendsto (fun j => q (Q j) (i j)) atTop atTop)
    (hf : Profile f a) :
    Tendsto (fun j => (∫ ξ, WallCos.weight (A j).F (A j).V (A j).W ξ *
      edges f (q (Q j) (i j)) ‖ξ‖) / (q (Q j) (i j))^d -
        (A j).V * coefficient (d+1) f) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  by_contra hn
  obtain ⟨φ,hφ,hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
  obtain ⟨n,_,ψ,hψ,ht⟩ := (isCompact_closedBall (0 : Euc (d+1)) 1).tendsto_subseq
    (x := fun j => axisUnit A (φ j)) (by
      intro j
      rw [mem_closedBall,dist_zero_right,axis_norm])
  let ρ := φ ∘ ψ
  let A' := fun j => A (ρ j)
  let C := max (referenceBound d) (5^(d+1) * unitBallVol (d+1))
  have hb (j) (ξ) : |WallCos.weight (A' j).F (A' j).V (A' j).W ξ| ≤ C :=
    ((A' j).bound_weight ξ).trans (le_max_left _ _)
  have hv j : |(A' j).V| ≤ C := by
    rw [abs_of_nonneg (show 0 ≤ (A' j).V from integral_nonneg (A' j).W_nonneg)]
    exact (A' j).volume_bound.trans (le_max_right _ _)
  have hh := hQ.comp (hφ.comp hψ).tendsto_atTop
  have h := model_limit (Nat.succ_pos d) hh (fun j => (A' j).plane.1) hb hv
    (ray_weight A' hh ht) hf
  obtain ⟨j,hj⟩ := (Metric.tendsto_nhds.mp h ε hε).exists
  exact hbad (ψ j) hj

theorem compare_limit (hd : 1 ≤ d) (H : Paths (fun j => (Q j).table (i j)))
    (hQ : Tendsto (fun j => q (Q j) (i j)) atTop atTop)
    (B : Edges.Band) (hb : 0 < b) (he : B.R*b = duration d)
    (hg : Guard f a (B.guardProfile b) (B.R*b)) (hf : Shortenable f a) :
    Tendsto (fun j => (A j).compare f) atTop (𝓝 0) := by
  have h := (mass_limit A hd H hQ B hb he hg hf).sub (reference_limit A hQ hf.profile)
  rw [sub_zero] at h
  refine h.congr' (.of_forall fun j => ?_)
  dsimp only [Window.compare,Edges.loss]
  ring

end Stacks.Polytope.Sample
