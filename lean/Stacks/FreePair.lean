-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PatchTrace

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real
open scoped RealInnerProductSpace FourierTransform ContDiff

namespace Stacks.FreeWave
variable {d : ℕ} {g : Euc d → ℂ}

open Drum.Projection Drum.UpperTrial
variable {D : Set (Euc d)} {k : ℝ} (S : Patch.Spectrum D k)

/-- The input is supported in the domain. The output may cross the wall.
Only the input needs its expansion in the Dirichlet form norm. -/
theorem pairing {v w : Euc d → ℝ} (hv : v ∈ testFunctions D)
    (hw : w ∈ testFunctions univ) :
    HasSum (fun j => l2Inner (S.φ j) v * l2Inner (S.φ j) w) (l2Inner v w) := by
  let u : testFunctions D := ⟨v,hv⟩
  let t : testFunctions univ := ⟨w,hw⟩
  let z := liftCore D u
  let y := liftCore univ t
  have hz : Represents univ z v := (Represents.core u).enlarge (subset_univ _)
  have hy : Represents univ y w := Represents.core t
  have hc (j) : Represents univ (S.b j) (S.φ j) :=
    (S.basis.rep j).enlarge (subset_univ _)
  have hm : z ∈ form D := (Represents.core u).mem
  have h := sumForm S.dim S.domain S.basis.toModes hm
  have h₁ := (lowL d).hasSum h
  have h₂ := (innerSL ℝ (low y)).hasSum h₁
  rw [hz.inner hy,real_inner_comm]
  refine h₂.congr_fun fun j => ?_
  symm
  change ⟪low y,low (⟪low (S.b j),low z⟫ • S.b j)⟫ = _
  rw [show low (⟪low (S.b j),low z⟫ • S.b j) =
      ⟪low (S.b j),low z⟫ • low (S.b j) from map_smul (lowL d) _ _,
      real_inner_smul_right,real_inner_comm (low (S.b j)) (low y),(hc j).inner hz,(hc j).inner hy]

theorem quadratic {v w : Euc d → ℝ} (hv : v ∈ testFunctions D) (hw : w ∈ testFunctions univ)
    {a : ℕ → ℝ} (h : ∀ j, l2Inner (S.φ j) w = a j * l2Inner (S.φ j) v) :
    (∑' j, a j * (l2Inner (S.φ j) v)^2) = ∫ x, v x * w x := by
  refine HasSum.tsum_eq ((pairing S hv hw).congr_fun fun j => ?_)
  rw [h j]
  ring

end Stacks.FreeWave
