-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.FreeAffine
public import Stacks.ModeAverage
public import Stacks.FreePair

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real
open scoped RealInnerProductSpace FourierTransform ContDiff

namespace Stacks.FreeWave
variable {d : ℕ} {g : Euc d → ℂ}

variable {D : Set (Euc d)} {k r a R : ℝ} {f : ℝ → ℝ}
  (S : Patch.Spectrum D k)

def LocalSolution (u : Euc d → ℝ) (a : ℝ) : Prop :=
  ∀ t : ℝ, |t| < a → ∀ j : ℕ,
    (∫ x, S.φ j x * lap (wave (start u) t) x) =
      -dirichletEig0 D j * (∫ x, S.φ j x * wave (start u) t x)

/-- The input on the complete space can include a reflected copy of
the original smooth test, provided that it agrees inside the domain. -/
theorem form_identity {u v : Euc d → ℝ} (hu : u ∈ testFunctions univ)
    (hv : v ∈ testFunctions D) (he : ∀ x ∈ D, u x = v x)
    (hw : LocalSolution S u a) (hp : 0 < r)
    (hf : Edges.Test f R) (hr : Edges.Rapid f)
    (ht : 2*π*r*R < a) :
    (∑' j, f (r * Real.sqrt (dirichletEig0 D j)) * (l2Inner (S.φ j) v)^2) =
      ∫ x, v x * filterWave (start u) f r x := by
  apply quadratic S hv (filtered_test S.dim hu hf hr hp)
  intro j
  have h₁ (s) (hs : |s| < a) :
      (∫ x, S.φ j x * lap (wave (start u) s) x) =
      -(Real.sqrt (dirichletEig0 D j))^2 * (∫ x, S.φ j x * wave (start u) s x) := by
    rw [Real.sq_sqrt (dirichletEig0_nonneg _ _)]
    exact hw s hs j
  have h := selected (start_moments hu) hf hr (LocalCount.mode_integrable S j) hp ht h₁
  rw [initial hu] at h
  refine h.trans ?_
  congr 1
  apply integral_congr_ae
  exact .of_forall fun x => by
    by_cases hx : x ∈ D
    · simp [he x hx]
    simp [S.basis.off j x hx]

end Stacks.FreeWave
