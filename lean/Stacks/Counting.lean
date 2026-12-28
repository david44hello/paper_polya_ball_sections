-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.Wave
public import Drum.Proofs.Spectrum

@[expose] public section
open Drum MeasureTheory
namespace Stacks

/-- Positive volume and a finite-volume Poincaré inequality give a *strictly*
positive lower bound even at the infimum of the Rayleigh quotients. -/
theorem eigenvalue_pos {d : ℕ} (hd : 1 ≤ d) {U : Set (Euc d)}
    (hU : IsFiniteVolOpen U) (k : ℕ) : 0 < dirichletEig0 U k := by
  obtain ⟨c, hc, hp⟩ := core_poincare hd hU
  apply lt_of_lt_of_le hc
  apply le_csInf (eigSet_nonempty hd hU.1 (nonempty_of_measure_ne_zero hU.2.1.ne') k)
  rintro m ⟨V, hv, hdim, hmax⟩
  have hv' : V ≠ ⊥ := by
    intro h
    rw [h] at hdim
    simp at hdim
  obtain ⟨u, hu, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hv'
  have htest := hv hu
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hne
  change u x ≠ 0 at hx
  have hsupp : HasCompactSupport (fun y => u y ^ 2) :=
    htest.2.1.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)
  have hm : 0 < mass u :=
    (htest.1.continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_ne_zero
      hsupp (fun _ => sq_nonneg _) (pow_ne_zero 2 hx)
  exact le_of_mul_le_mul_right ((hp u htest).trans (hmax u hu)) hm

/-- Theorem 1.1, equivalence of the two strict formulations. No section
hypothesis is needed for the equivalence. Counts include the endpoint. -/
theorem theorem_1_1_equivalence {d : ℕ} (hd : 1 ≤ d) {U : Set (Euc d)}
    (hU : IsFiniteVolOpen U) :
    (∀ E : ℝ, 0 < E → (dirichletCount U E : ℝ) <
      unitBallVol d / (2 * Real.pi) ^ d * vol U * E ^ ((d : ℝ) / 2)) ↔
    (∀ k : ℕ, 1 ≤ k →
      4 * Real.pi ^ 2 * ((k : ℝ) / (unitBallVol d * vol U)) ^ (2 / (d : ℝ)) <
        dirichletEig U k) :=
  Wave.dirichletCount_lt_iff_dirichletEig_gt hd hU
    (dirichletEig0_mono hd hU.1 (nonempty_of_measure_ne_zero hU.2.1.ne'))
    (eigenvalue_pos hd hU) (dirichletEig0_tendsto_atTop hd hU)

end Stacks
