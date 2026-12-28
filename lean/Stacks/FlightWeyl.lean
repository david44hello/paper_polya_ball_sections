-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.FlightPhysical

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Stacks.Packets
namespace Stacks.Polytope
variable {d M : ℕ} {P : ℕ → Body (d+1) M} {k : ℕ → ℝ}

theorem Sequence.paths (S : Sequence P k) (hd : 1 ≤ d) : S.RegularPaths := by
  intro φ hφ i a _ hreg hc r hr hs
  let Q := fun n => S.Q (φ n)
  let h : Moving (fun n => (Q n).table (i n)) S.G S.L a S.T (shrinkFactor S.R * r) :=
    { walls := fun n => (Q n).H.walls
      pairs := S.D ∘ φ
      center := fun n => (Q n).refPoint (i n)
      map := fun n => (Q n).H.x.reverseMap
      size := fun n => (Q n).ratio (i n)
      index := fun n => (Q n).idx (i n)
      bound := fun n => (Q n).H.walls_bound
      meets := fun n => S.meets (φ n)
      hw := (S.W.comp hφ).limit
      hd := S.converges.comp hφ.tendsto_atTop
      hc := hc
      hm := S.reverse.comp hφ.tendsto_atTop
      hs := (hs.const_mul (shrinkFactor S.R)).congr' (.of_forall fun n => by
        dsimp only
        rw [Sample.ratio,Sample.radius_eq,mul_div_assoc]
        rfl)
      room := fun n => (Q n).normalized_room _
      side := fun n => (Q n).normalized_side _
      norm := fun n => (Q n).normalized_norm _
      shift := fun n => (Q n).normalized_shift _ }
  exact h.paths (by omega) hreg (mul_pos (factor_bounds S.large).1 hr)

theorem geometry (hd : 1 ≤ d) : PathGeometry d M :=
  fun S => S.paths hd

/-- Part A, Theorem A1.5. Uniform two-term expansion with fixed facet
bound, with no restriction on the aspect ratio or smallest angle. -/
theorem two_term (hd : 2 ≤ d) : UniformWeyl d M := by
  cases d with
  | zero => omega
  | succ d => exact packet_weyl (by omega) (geometry (by omega))

/-- The three-dimensional deficit and high-index strict bound take `Stretch.PlanarCount` here.
`PaperStatements.lean` supplies it from `Stacks.Paper.planar_count`. -/
theorem polytope_three (hm : 4 ≤ M) (tw : Stretch.PlanarCount) :
    UniformWeyl 3 M ∧ UniformGap M ∧ HighIndex M :=
  packet_three hm (geometry (by decide)) tw

end Stacks.Polytope
