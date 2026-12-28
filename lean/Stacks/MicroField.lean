-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.MicroBand

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Packets Stacks.FreeWave Metric
open scoped ContDiff RealInnerProductSpace FourierTransform
namespace Stacks.Micro
variable {d : ℕ} {D : Set (Euc d)} {k : ℝ} (S : Patch.Spectrum D k)
    {v : Euc d → ℝ} {w : Euc d} {A : ℝ}

/-- Finite superposition in a semiclassical window. Time is physical. -/
def field (I : Finset ℕ) (a : ℕ → ℝ) (x : Euc d) :=
  ∑ i ∈ I, a i * S.φ i x

variable {u : Euc d → ℝ}

theorem field_lp (I : Finset ℕ) (a : ℕ → ℝ) : MemLp (field S I a) 2 := by
  exact memLp_finsetSum I (f := fun i x => a i * S.φ i x) (fun i _ => (S.basis.rep i).lp.const_mul (a i))

theorem field_pair (I : Finset ℕ) (a : ℕ → ℝ) (hu : MemLp u 2) :
    (∫ x, field S I a x * u x) = ∑ i ∈ I, a i * project S u i := by
  have hi i : Integrable (fun x => S.φ i x * u x) := (S.basis.rep i).lp.integrable_mul hu
  simp only [field,Finset.sum_mul,mul_assoc]
  rw [integral_finsetSum _ (fun i _ => (hi i).const_mul (a i))]
  simp only [integral_const_mul,project,l2Inner]

theorem field_projection (I : Finset ℕ) (a : ℕ → ℝ) (m : ℕ) (hm : m ∈ I) :
    project S (field S I a) m = a m := by
  change (∫ x, S.φ m x * field S I a x) = _
  simp_rw [mul_comm (S.φ m _),field_pair S I a (S.basis.rep m).lp]
  change (∑ i ∈ I, a i * l2Inner (S.φ i) (S.φ m)) = _
  simp [S.basis.orth_real,hm]

theorem field_mass (I : Finset ℕ) (a : ℕ → ℝ) :
    mass (field S I a) = ∑ i ∈ I, (a i)^2 := by
  simp only [mass,sq]
  rw [field_pair S I a (field_lp S I a)]
  exact Finset.sum_congr rfl fun i hi => by rw [field_projection S I a i hi]

def coeff (u : Euc d → ℝ) (t : ℝ) (i : ℕ) :=
  Real.cos (angle D t i) * project S u i

def part (A : ℝ) (u : Euc d → ℝ) (t : ℝ) := field S (band S A) (coeff S u t)

theorem part_mass (hu : MemLp u 2) (A t : ℝ) : mass (part S A u t) ≤ mass u := by
  rw [part,field_mass]
  refine le_trans (Finset.sum_le_sum (s := band S A) (g := fun i => project S u i ^ 2)
    (fun i _ => ?_)) ((bessel S hu _).trans (setIntegral_le_integral hu.integrable_sq
      (.of_forall fun _ => sq_nonneg _)))
  rw [coeff,mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (by
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (Real.abs_cos_le_one _) 2)

end Stacks.Micro
