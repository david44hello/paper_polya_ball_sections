-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PacketBessel

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Stacks.FreeWave
open scoped RealInnerProductSpace ContDiff

namespace Stacks.Packets

variable {d : ℕ} {D : Set (Euc d)} {k : ℝ} (S : Patch.Spectrum D k)

variable (θ : ℕ → ℝ) {v u w z e : Euc d → ℝ}

def atTime (u v : Euc d → ℝ) (n : ℕ) :=
  correlation S u v (fun j => n * θ j)

def Advances (u w z e : Euc d → ℝ) : Prop :=
  ∀ j, 2 * Real.cos (θ j) * project S u j =
    project S w j + project S z j + project S e j

private theorem series (hu : MemLp u 2) (hv : MemLp v 2) (n : ℕ) :
    HasSum (fun i => Real.cos (n * θ i) * project S u i * project S v i) (atTime S θ u v n) :=
  (mixed S hu hv (fun i => Real.cos (n * θ i)) fun _ => Real.abs_cos_le_one _).hasSum

theorem recursion (hu : MemLp u 2) (hw : MemLp w 2) (hz : MemLp z 2)
    (he : MemLp e 2) (hv : MemLp v 2) (ha : Advances S θ u w z e) (n : ℕ) :
    atTime S θ u v (n+2) + atTime S θ u v n -
      (atTime S θ w v (n+1) + atTime S θ z v (n+1)) = atTime S θ e v (n+1) := by
  have hs := ((series S θ hu hv (n+2)).add (series S θ hu hv n)).sub
    ((series S θ hw hv (n+1)).add (series S θ hz hv (n+1)))
  apply HasSum.unique hs
  refine (series S θ he hv (n+1)).congr_fun fun i => ?_
  have hc : Real.cos ((n+2 : ℕ) * θ i) + Real.cos (n * θ i) =
      Real.cos ((n+1 : ℕ) * θ i) * (2 * Real.cos (θ i)) := by
    rw [Real.cos_add_cos, show (↑(n+2 : ℕ)*θ i + ↑n*θ i)/2 = ↑(n+1 : ℕ)*θ i by push_cast;ring,
      show (↑(n+2 : ℕ)*θ i - ↑n*θ i)/2 = θ i by push_cast;ring]
    ring
  rw [← add_mul,← add_mul,hc,mul_assoc (Real.cos _) _ (project S u _),ha i]
  ring

theorem first (hu : MemLp u 2) (hw : MemLp w 2) (hz : MemLp z 2)
    (he : MemLp e 2) (hv : MemLp v 2) (ha : Advances S θ u w z e) :
    2 * atTime S θ u v 1 - (atTime S θ w v 0 + atTime S θ z v 0) =
      atTime S θ e v 0 := by
  have hs := ((series S θ hu hv 1).mul_left 2).sub
    ((series S θ hw hv 0).add (series S θ hz hv 0))
  apply HasSum.unique hs
  refine (series S θ he hv 0).congr_fun fun i => ?_
  simp only [Nat.cast_zero,zero_mul,Real.cos_zero,one_mul,Nat.cast_one]
  rw [← mul_assoc,← mul_assoc,ha i]
  ring

theorem start {U : Set (Euc d)} (hu : u ∈ testFunctions U) (hv : v ∈ testFunctions D) :
    atTime S θ u v 0 = ∫ x, u x * v x := by
  have hh : u ∈ testFunctions univ := ⟨hu.1,hu.2.1,subset_univ _⟩
  rw [atTime,correlation]
  apply HasSum.tsum_eq
  have h := FreeWave.pairing S hv hh
  have he : l2Inner v u = ∫ x, u x * v x :=
    integral_congr_ae (.of_forall fun x => mul_comm _ _)
  rw [← he]
  refine h.congr_fun fun j => ?_
  simp only [Nat.cast_zero,zero_mul,Real.cos_zero,one_mul,project]
  exact mul_comm _ _

end Stacks.Packets
