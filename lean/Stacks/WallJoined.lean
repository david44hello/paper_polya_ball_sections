-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.WallFlat
public import Stacks.WallProfile

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Stacks.WallCos
namespace Stacks.Polytope
variable {d M : ℕ}

theorem Sequence.from_propagation {P : ℕ → Body (d+1) M} {k : ℕ → ℝ}
    (S : Sequence P k) (h : FlatPropagation d) : S.Flat := by
  obtain ⟨C,hc,hW⟩ := normal_uniform d
  exact S.apply_local h ⟨C,hc,fun j i A => hW _ _ _ (S.Q j).H.slow i A.F A.a⟩

def Retained (d M : ℕ) : Prop :=
  ∀ {P : ℕ → Body d M} {k : ℕ → ℝ} (S : Sequence P k), S.RegularWaves

theorem waves_of_propagation (h : FlatPropagation d) (hr : Retained (d+1) M) :
    Waves (d+1) M :=
  fun S => ⟨S.from_propagation h,hr S⟩

theorem local_weyl (hd : 1 ≤ d) (h : FlatPropagation d) (hr : Retained (d+1) M) :
    UniformWeyl (d+1) M :=
  sharp_weyl (by omega) (waves_of_propagation h hr)

theorem local_three (hm : 4 ≤ M) (h : FlatPropagation 2) (hr : Retained 3 M)
    (tw : Stretch.PlanarCount) :
    UniformWeyl 3 M ∧ UniformGap M ∧ HighIndex M :=
  sharp_three hm (waves_of_propagation h hr) tw

end Stacks.Polytope
