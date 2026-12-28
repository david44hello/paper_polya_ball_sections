-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.MicroModes

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Packets Stacks.FreeWave Metric
open scoped ContDiff RealInnerProductSpace
namespace Stacks.Micro
variable {d : ℕ} {D E : Set (Euc d)} {k r : ℝ} (S : Patch.Spectrum D k)
variable {χ v u : Euc d → ℝ} {g : Fin d → Euc d → ℝ}

open Stacks.Short
variable {A C : ℝ} {I : Finset ℕ} {l c : ℕ → ℝ} {u₀ u₁ : ℕ → Euc d → ℝ}

def restricted (S : Patch.Spectrum D k) (χ : Euc d → ℝ) (c : ℕ → ℝ) (i : ℕ) (x : Euc d) :=
  c i * (χ x * S.φ i x)

def generated (S : Patch.Spectrum D k) (χ : Euc d → ℝ) (c : ℕ → ℝ)
    (G : ℕ → Fin d → Euc d → ℝ) (i : ℕ) (x : Euc d) :=
  c i * commutator χ (S.φ i) (G i) x

theorem restrict_mass (hb : ∀ x, |χ x| ≤ 1) (I : Finset ℕ) (c a : ℕ → ℝ) :
    mass (fun x => ∑ i ∈ I, a i * restricted S χ c i x) ≤ ∑ i ∈ I, (a i * c i)^2 := by
  rw [← field_mass S]
  apply integral_mono_of_nonneg (.of_forall fun x => sq_nonneg _)
    (field_lp S I (fun i => a i * c i)).integrable_sq (.of_forall fun x => ?_)
  dsimp only
  have he : (∑ i ∈ I, a i * restricted S χ c i x) =
      χ x * field S I (fun i => a i * c i) x := by
    simp only [field,restricted,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [he,mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (by
    simpa using pow_le_pow_left₀ (abs_nonneg _) (hb x) 2)

theorem restrict_oscillate (I : Finset ℕ) (c : ℕ → ℝ) (t : ℝ) (x : Euc d) :
    oscillate I (fun i => Real.sqrt (dirichletEig0 D i)) (restricted S χ c) t x =
      χ x * field S I (fun i => Real.cos (angle D t i)*c i) x := by
  simp only [oscillate,restricted,field,angle,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem restrict_equation (n : ℕ) (a : ℝ) (hd : WeakGradient (S.φ n) g)
    (hg : ∀ i, MemLp (g i) 2) (hχ : χ ∈ testFunctions univ) (hv : v ∈ testFunctions E)
    (hs : ∀ x ∈ tsupport χ, x ∈ E → x ∈ D) :
    (∫ x, a * (χ x * S.φ n x) * lap v x) + (Real.sqrt (dirichletEig0 D n))^2 *
      (∫ x, a * (χ x * S.φ n x) * v x) = ∫ x, a * commutator χ (S.φ n) g x * v x := by
  simp only [mul_assoc a,integral_const_mul,Real.sq_sqrt (dirichletEig0_nonneg D n)]
  rw [mul_left_comm (dirichletEig0 D n) a,← mul_add,localized_lap S n hd hg hχ hv hs]

end Stacks.Micro
