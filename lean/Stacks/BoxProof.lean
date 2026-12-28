-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.BoxMoving
public import Stacks.SplitBoxes

@[expose] public noncomputable section

open Drum Set MeasureTheory Filter Topology

namespace Stacks.Boxes
open Stretch
variable {d : ℕ}

/-- Lemma A4.1 in the prescribed splitting. We use expanding Dirichlet
products on both sides. No Neumann eigenfunction theorem is needed. -/
theorem comparisons (sard : Sard d) : Splitting.Comparisons d := by
  intro x U F k hu hk ht C L hC hL hmetric
  let A := fun j => diagonal (L j)
  let V := fun j => C j ⁻¹' (x j).U
  have good (j : ℕ) : IsBoundedPosOpen (region F.dim (A j) (V j)) := by
    let B := (undo F.dim (A j)).trans (C j)
    have he : region F.dim (A j) (V j) = B.symm '' (x j).U :=
      (B.symm.image_eq_preimage_symm _).symm
    rw [he]
    exact good_map _ (x j).hU
  let R : Run d F.m F.p :=
    ⟨F.dim,F.hm,F.hp,A,diagonal_expands hL,V,good,fun j => (x j).freq,k,hk,ht⟩
  have hc : Shape R (F.body U) :=
    ⟨F.body_open hu.smooth.1,F.body_bounded hu.smooth.1,
      compact_inclusion hu hC,outer_inclusion hu hC⟩
  refine hc.brackets (regular F sard hu.smooth hk) ?_
  filter_upwards [hmetric] with j hj
  change count (region F.dim (diagonal (L j)) (C j ⁻¹' (x j).U)) (x j).freq /
    jac (diagonal (L j)) = _
  rw [diagonal_volume hj.1,← normalize _ _ _ _ (fit_diagonal _ _ _ hj.1 hj.2)]

theorem split (sard : Sard d) : SplitBoxes d := Splitting.boxes (comparisons sard)

end Stacks.Boxes
