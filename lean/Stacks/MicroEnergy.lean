-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.MicroGrad

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Packets Stacks.FreeWave Metric
open scoped ContDiff RealInnerProductSpace FourierTransform
namespace Stacks.Micro

private theorem test_mul_lp {d : ℕ} {v u : Euc d → ℝ} (hv : v ∈ testFunctions univ)
    (hu : MemLp u 2) : MemLp (fun x => v x * u x) 2 := by
  obtain ⟨C, hC⟩ := hv.2.1.exists_bound_of_continuous hv.1.continuous
  refine hu.of_le_mul (c := C) (hv.1.continuous.aestronglyMeasurable.mul
    hu.aestronglyMeasurable) (.of_forall fun x => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

/-- The cutoff source is in real L² for any L² field and L² gradient components. -/
theorem comm_lp {d : ℕ} {χ u : Euc d → ℝ} {g : Fin d → Euc d → ℝ}
    (hχ : χ ∈ testFunctions univ) (hu : MemLp u 2) (hg : ∀ i, MemLp (g i) 2) :
    MemLp (fun x => FreeWave.lap χ x * u x + 2 * ∑ i, pd i χ x * g i x) 2 := by
  have hs : MemLp (fun x => ∑ i, pd i χ x * g i x) 2 :=
    memLp_finsetSum Finset.univ (f := fun i x => pd i χ x * g i x)
      (fun i _ => test_mul_lp (pd_mem hχ i) (hg i))
  exact (test_mul_lp (lap_mem hχ) hu).add (hs.const_mul 2)

private theorem test_sq_bound {d : ℕ} {v : Euc d → ℝ} (hv : v ∈ testFunctions univ) :
    ∃ L : ℝ, 0 < L ∧ ∀ x, v x ^ 2 ≤ L := by
  obtain ⟨C, hC⟩ := hv.2.1.exists_bound_of_continuous hv.1.continuous
  refine ⟨C ^ 2 + 1, by positivity, fun x => ?_⟩
  exact (sq_le_sq.mpr ((hC x).trans (le_abs_self C))).trans (le_add_of_nonneg_right zero_le_one)

private theorem comm_mass {d : ℕ} {χ u : Euc d → ℝ} {g : Fin d → Euc d → ℝ}
    (hχ : χ ∈ testFunctions univ) (hu : MemLp u 2) (hg : ∀ i, MemLp (g i) 2)
    {L P : ℝ} (hL : ∀ x, FreeWave.lap χ x ^ 2 ≤ L)
    (hP : ∀ x, (∑ i, pd i χ x ^ 2) ≤ P) :
    (∫ x, (FreeWave.lap χ x * u x + 2 * ∑ i, pd i χ x * g i x) ^ 2) ≤
      2 * L * mass u + 8 * P * (∑ i, ∫ x, g i x ^ 2) := by
  have hi : Integrable (fun x => ∑ i, g i x ^ 2) :=
    integrable_finsetSum _ fun i _ => (hg i).integrable_sq
  rw [mass, ← integral_finsetSum _ (fun i _ => (hg i).integrable_sq),
    ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hu.integrable_sq.const_mul _) (hi.const_mul _)]
  apply integral_mono (comm_lp hχ hu hg).integrable_sq
    ((hu.integrable_sq.const_mul _).add (hi.const_mul _))
  intro x
  dsimp only [Pi.add_apply]
  have h₁ := mul_le_mul_of_nonneg_right (hL x) (sq_nonneg (u x))
  have h₂ := (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => pd i χ x)
    (fun i => g i x)).trans (mul_le_mul_of_nonneg_right (hP x)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  nlinarith only [h₁, h₂, sq_nonneg (FreeWave.lap χ x * u x - 2 * ∑ i, pd i χ x * g i x)]

private theorem comm_sum {d : ℕ} {D : Set (Euc d)} {k : ℝ} (S : Patch.Spectrum D k)
    (χ : Euc d → ℝ) (g : ℕ → Fin d → Euc d → ℝ) (I : Finset ℕ) (a : ℕ → ℝ) (x : Euc d) :
    (∑ j ∈ I, a j * (FreeWave.lap χ x * S.φ j x + 2 * ∑ i, pd i χ x * g j i x)) =
      FreeWave.lap χ x * field S I a x +
        2 * ∑ i, pd i χ x * (∑ j ∈ I, a j * g j i x) := by
  simp only [field, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- A uniform source estimate on the spectral band, including the coefficients
of the wave at any fixed time. -/
theorem energy_cut {d : ℕ} {χ : Euc d → ℝ} (hχ : χ ∈ testFunctions univ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {D : Set (Euc d)} {k : ℝ} (S : Patch.Spectrum D k)
      (g : ℕ → Fin d → Euc d → ℝ), (∀ j i, MemLp (g j i) 2) →
      (∀ (I : Finset ℕ) (a : ℕ → ℝ),
        (∑ i : Fin d, ∫ x, (∑ j ∈ I, a j * g j i x)^2) =
        ∑ j ∈ I, dirichletEig0 D j * (a j)^2) →
      ∀ (A : ℝ), 1 ≤ A → ∀ a : ℕ → ℝ,
      (∫ x, (∑ j ∈ band S A, a j *
        (FreeWave.lap χ x * S.φ j x + 2 * ∑ i, pd i χ x * g j i x))^2) ≤
      C * A^2 * (∑ j ∈ band S A, (a j)^2) := by
  obtain ⟨L, hL, hl⟩ := test_sq_bound (lap_mem hχ)
  choose B hB hb using fun i => test_sq_bound (pd_mem hχ i)
  let P := ∑ i, B i
  have hP : 0 ≤ P := Finset.sum_nonneg fun i _ => (hB i).le
  have hp (x) : (∑ i, pd i χ x ^ 2) ≤ P := Finset.sum_le_sum fun i _ => hb i x
  refine ⟨2 * L + 32 * P, by positivity, ?_⟩
  intro D k S g hg he A hA a
  let I := band S A
  let G (i : Fin d) (x : Euc d) := ∑ j ∈ I, a j * g j i x
  have hG (i) : MemLp (G i) 2 :=
    memLp_finsetSum I (f := fun j x => a j * g j i x) (fun j _ => (hg j i).const_mul _)
  have hband : (∑ i, ∫ x, G i x ^ 2) ≤ (2 * A) ^ 2 * (∑ j ∈ I, (a j) ^ 2) := by
    unfold G
    rw [he, Finset.mul_sum]
    exact Finset.sum_le_sum fun j hj =>
      mul_le_mul_of_nonneg_right ((mem_band S j).mp hj).2 (sq_nonneg _)
  simp_rw [comm_sum S χ g]
  refine (comm_mass hχ (field_lp S I a) hG hl hp).trans ?_
  rw [field_mass]
  have hm := mul_le_mul_of_nonneg_right (one_le_pow₀ hA (n := 2))
    (Finset.sum_nonneg (s := I) (f := fun j => (a j) ^ 2) fun _ _ => sq_nonneg _)
  rw [one_mul] at hm
  refine (add_le_add (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 2 * L))
    (mul_le_mul_of_nonneg_left hband (by positivity : 0 ≤ 8 * P))).trans_eq ?_
  unfold I
  ring

end Stacks.Micro
