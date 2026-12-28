-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.MicroResidue
public import Stacks.SmoothTune

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Packets Stacks.FreeWave Metric
open scoped ContDiff RealInnerProductSpace FourierTransform
namespace Stacks.Micro
variable {d : ℕ} {D : Set (Euc d)} {k : ℝ} (S : Patch.Spectrum D k)
    {v : Euc d → ℝ} {w : Euc d} {A : ℝ}

def band (A : ℝ) :=
  ((retune S (2*A)).active).filter (fun i => A^2 / 4 ≤ dirichletEig0 D i)

theorem mem_band (i : ℕ) : i ∈ band S A ↔ dirichletEig0 D i ∈ Icc (A^2/4) ((2*A)^2) := by
  rw [band,Finset.mem_filter,(retune S (2*A)).mem_active,mem_Icc,and_comm]

theorem off_band (hv : v ∈ testFunctions D) {i : ℕ} (hi : i ∉ band S A) :
    A^4 * project S v i ^ 2 ≤ 4 * project S (residue v A) i ^ 2 := by
  rw [project_residue S hv,mul_pow,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [mem_band,mem_Icc,not_and_or,not_le,not_le] at hi
  have he : A^2 ≤ 2*|A^2-dirichletEig0 D i| := by
    rcases hi with hu|hu
    · linarith [le_abs_self (A^2-dirichletEig0 D i),sq_nonneg A]
    linarith [neg_le_abs (A^2-dirichletEig0 D i),sq_nonneg A]
  have hb := pow_le_pow_left₀ (sq_nonneg A) he 2
  rwa [mul_pow,sq_abs,show (A^2)^2 = A^4 by ring,show (2:ℝ)^2=4 by norm_num] at hb

theorem outside_bound (hv : v ∈ testFunctions D) (I : Finset ℕ) (hi : Disjoint I (band S A)) :
    A^4 * (∑ i ∈ I, project S v i ^ 2) ≤ 4 * mass (residue v A) := by
  have hu := lp_test (residue_test (A := A) hv)
  have he : ∑ i ∈ I, project S (residue v A) i ^ 2 ≤ mass (residue v A) :=
    (bessel S hu I).trans (setIntegral_le_integral hu.integrable_sq (.of_forall fun _ => sq_nonneg _))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 4))
  rw [Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi' => off_band S hv (Finset.disjoint_left.mp hi hi')

theorem total (hv : v ∈ testFunctions D) :
    HasSum (fun i => project S v i ^ 2) (mass v) := by
  simpa only [project,mass,sq,l2Inner] using pairing S hv
    (show v ∈ testFunctions univ from ⟨hv.1,hv.2.1,subset_univ _⟩)

theorem missed (hv : v ∈ testFunctions D) (hw : ‖w‖ = 1) {R : ℝ} (hR : 1 ≤ 2*π*R)
    (b : ℝ) :
    mass (pulse v (R • w) b) -
      (∑ i ∈ band S (2*π*R), project S (pulse v (R • w) b) i ^ 2) ≤
       4 * cost v w / (2*π*R)^2 := by
  let u := pulse v (R • w) b
  let A := 2*π*R
  let F := band S A
  have hu : u ∈ testFunctions D := pulse_test hv _ _
  refine le_of_tendsto ((total S hu).sub_const (∑ i ∈ F, project S u i ^ 2)) ?_
  filter_upwards [eventually_ge_atTop F] with I hI
  change (∑ i ∈ I, project S u i ^ 2) - (∑ i ∈ F, project S u i ^ 2) ≤ 4*cost v w / A^2
  rw [← Finset.sum_sdiff_eq_sub hI]
  have he := outside_bound S hu (I \ F) (show Disjoint _ (band S A) from Finset.sdiff_disjoint)
  have hx := he.trans (mul_le_mul_of_nonneg_left (residue_bound hv hw hR b) (by norm_num))
  have hp : 0 < A := zero_lt_one.trans_le hR
  rw [le_div_iff₀ (by positivity : 0 < A^2)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < A^2)
  change A^4 * (∑ i ∈ I \ F, project S u i ^ 2) ≤ 4*(A^2*cost v w) at hx
  linarith only [hx]

end Stacks.Micro
