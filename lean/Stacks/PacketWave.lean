-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PacketTransfer

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Stacks.FreeWave
open scoped RealInnerProductSpace ContDiff

namespace Stacks.Packets

variable {d : ℕ} {D : Set (Euc d)} {k : ℝ} (S : Patch.Spectrum D k)

variable {v u w z : Euc d → ℝ} {a t : ℝ}

def angle (D : Set (Euc d)) (t : ℝ) (j : ℕ) := Real.sqrt (dirichletEig0 D j) * t

theorem evolve_mode (hu : u ∈ testFunctions univ)
    (he : ∀ x ∈ D, u x = v x) (hw : LocalSolution S u a) (ht : |t| < a) (j : ℕ) :
    project S (wave (FreeWave.start u) t) j = Real.cos (angle D t j) * project S v j := by
  have h₁ (s) (hs : |s| < a) :
      (∫ x, S.φ j x * lap (wave (FreeWave.start u) s) x) =
      -(Real.sqrt (dirichletEig0 D j))^2 * (∫ x, S.φ j x * wave (FreeWave.start u) s x) := by
    rw [Real.sq_sqrt (dirichletEig0_nonneg _ _)]
    exact hw s hs j
  have h := coefficient (start_moments hu) (LocalCount.mode_integrable S j) h₁ ht
  rw [initial hu] at h
  refine h.trans ?_
  congr 1
  apply integral_congr_ae
  exact .of_forall fun x => by
    by_cases hx : x ∈ D
    · simp [he x hx]
    simp [S.basis.off j x hx]

def error (u w z : Euc d → ℝ) (t : ℝ) (x : Euc d) :=
  2 * wave (FreeWave.start u) t x - (w x + z x)

theorem advance_of_wave (hu : u ∈ testFunctions univ)
    (he : ∀ x ∈ D, u x = v x) (hw : LocalSolution S u a) (ht : |t| < a)
    (h₁ : w ∈ testFunctions D) (h₂ : z ∈ testFunctions D) :
    MemLp (error u w z t) 2 ∧ Advances S (angle D t) v w z (error u w z t) := by
  have hb := wave_test S.dim hu t
  have hf : error u w z t ∈ testFunctions univ :=
    (testFunctions univ).sub_mem ((testFunctions univ).smul_mem (2 : ℝ) hb)
      ((testFunctions univ).add_mem ⟨h₁.1,h₁.2.1,subset_univ _⟩ ⟨h₂.1,h₂.2.1,subset_univ _⟩)
  refine ⟨hf.1.continuous.memLp_of_hasCompactSupport hf.2.1,fun j => ?_⟩
  have hi {g : Euc d → ℝ} {U : Set (Euc d)} (h : g ∈ testFunctions U) :
      Integrable (fun x => S.φ j x * g x) :=
    (S.basis.rep j).lp.integrable_mul (h.1.continuous.memLp_of_hasCompactSupport h.2.1 (p := 2))
  rw [mul_assoc,← evolve_mode S hu he hw ht j]
  unfold project l2Inner error
  simp_rw [mul_sub,mul_add,mul_left_comm _ (2:ℝ)]
  have hi' : Integrable (fun x => S.φ j x * w x + S.φ j x * z x) := (hi h₁).add (hi h₂)
  rw [integral_sub ((hi hb).const_mul _) hi',integral_const_mul,integral_add (hi h₁) (hi h₂)]
  ring

end Stacks.Packets
