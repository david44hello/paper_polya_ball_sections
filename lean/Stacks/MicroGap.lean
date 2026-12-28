-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.MicroField

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Packets Stacks.FreeWave Metric
open scoped ContDiff RealInnerProductSpace FourierTransform
namespace Stacks.Micro
variable {d : ℕ} {D : Set (Euc d)} {k : ℝ} (S : Patch.Spectrum D k)
    {v : Euc d → ℝ} {w : Euc d} {A : ℝ}

/-- Compare both a norm and a matrix element by their discarded mass. -/
theorem series_gap {a b : ℕ → ℝ} {u z : ℝ} (ha : HasSum a u) (hb : HasSum b z)
    (hle : ∀ i, |a i| ≤ b i) (I : Finset ℕ) :
    |u - ∑ i ∈ I, a i| ≤ z - ∑ i ∈ I, b i := by
  refine le_of_tendsto_of_tendsto ((ha.sub_const _).abs) (hb.sub_const _) ?_
  filter_upwards [eventually_ge_atTop I] with F hF
  change |(∑ i ∈ F, a i) - ∑ i ∈ I, a i| ≤ (∑ i ∈ F, b i) - ∑ i ∈ I, b i
  rw [← Finset.sum_sdiff_eq_sub hF,← Finset.sum_sdiff_eq_sub hF]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hle i)

theorem echo_gap (hv : v ∈ testFunctions D) (A t : ℝ) :
    |echo S v t - (∫ x, part S A v (2*π*t) x * v x)| ≤
      mass v - ∑ i ∈ band S A, project S v i ^ 2 := by
  rw [part,field_pair S _ _ (lp_test hv)]
  refine series_gap (a := fun i => coeff S v (2*π*t) i * project S v i) ?_
    (total S hv) ?_ (band S A)
  · exact (mixed S (lp_test hv) (lp_test hv) (fun i => Real.cos (angle D (2*π*t) i))
      (fun _ => Real.abs_cos_le_one _)).hasSum
  intro i
  rw [coeff,mul_assoc,← sq,abs_mul,abs_of_nonneg (sq_nonneg (project S v i))]
  exact mul_le_of_le_one_left (sq_nonneg _) (Real.abs_cos_le_one _)

theorem part_gap {u : Euc d → ℝ} (hu : u ∈ testFunctions D) (hv : v ∈ testFunctions D)
    (A t : ℝ) (he : ∀ i, project S u i = coeff S v t i) :
    mass (fun x => u x - part S A v t x) ≤ mass v - ∑ i ∈ band S A, project S v i ^ 2 := by
  have ha := series_gap (total S hu) (total S hv) (fun i => by
    rw [abs_of_nonneg (sq_nonneg _),he,coeff,mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (by
      simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (Real.abs_cos_le_one _) 2))
    (band S A)
  refine le_trans ?_ ((le_abs_self _).trans ha)
  let g := part S A v t
  have hg : MemLp g 2 := field_lp S _ _
  have hi : Integrable (fun x => g x * u x) := hg.integrable_mul (lp_test hu)
  have hh : (∫ x, g x * u x) = mass g := by
    unfold g part
    rw [field_pair S _ _ (lp_test hu),field_mass]
    simp only [he,sq]
  have hz (x) : (u x-g x)^2 = u x^2 + g x^2 - 2*(g x * u x) := by ring
  have hb : mass g = ∑ i ∈ band S A, project S u i ^ 2 := by
    unfold g part
    simp only [field_mass,he]
  change (∫ x, (u x-g x)^2) ≤ _
  simp_rw [hz]
  have hI : Integrable (fun x => u x^2 + g x^2) := (lp_test hu).integrable_sq.add hg.integrable_sq
  rw [integral_sub hI (hi.const_mul 2),
    integral_add (lp_test hu).integrable_sq hg.integrable_sq,integral_const_mul,hh,← hb]
  change mass u + mass g - 2*mass g ≤ _
  linarith

end Stacks.Micro
