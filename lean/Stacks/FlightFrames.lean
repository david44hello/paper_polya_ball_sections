-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.FlightControl

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Stacks.Polytope Metric
open scoped RealInnerProductSpace
namespace Stacks.Packets
variable {d M : ℕ} {P : ℕ → Body d M} {c w : Euc d} {t T δ : ℝ}
    {F : ℕ → ℝ → Place d}

namespace Place
variable (G : Place d) (B : Body d M) (i : Fin B.n)

theorem drift_add (w : Euc d) (t s : ℝ) :
    (G.drift w t).drift w s = G.drift w (t+s) := by
  simp only [drift,add_smul,add_assoc]

theorem drift_zero (w : Euc d) : G.drift w 0 = G := by simp [drift]

theorem drift_reverse (w : Euc d) (t : ℝ) :
    G.drift (-w) (-t) = G.drift w t := by simp [drift]

theorem turn_twice : (G.turnAt B i).turnAt B i = G := by
  have he : (B.mirrors.reflect i).trans ((B.mirrors.reflect i).trans G.A) = G.A := by
    ext x
    simp only [LinearIsometryEquiv.trans_apply,Mirrors.reflect_reflect]
  simp only [turnAt,B.involution,he,neg_neg]

theorem turn_drift (w : Euc d) (t : ℝ) :
    (G.turnAt B i).drift w t = (G.drift w t).turnAt B i := by
  have hr : (B.mirrors.reflect i).symm = B.mirrors.reflect i := by
    apply LinearIsometryEquiv.ext
    intro x
    apply (B.mirrors.reflect i).injective
    rw [LinearIsometryEquiv.apply_symm_apply,Mirrors.reflect_reflect]
  simp only [drift,turnAt,Body.image,LinearIsometryEquiv.symm_trans,
    LinearIsometryEquiv.trans_apply,hr,map_add,map_smul]
  rw [add_right_comm]

theorem turn_branch {J K : Place d} {w : Euc d} {s t : ℝ}
    (hj : Branch B i (G.drift w s) J)
    (hk : Branch B i (G.drift w (s+t)) K) :
    Branch B i (J.drift w t) K := by
  rcases hj with rfl|rfl
  · rwa [drift_add]
  rw [turn_drift,drift_add]
  unfold Branch
  rw [turn_twice,or_comm]
  exact hk

end Place
end Stacks.Packets
