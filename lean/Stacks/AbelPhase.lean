-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.AbelWeight

@[expose] public section

noncomputable section
namespace Stacks.Abel

open MeasureTheory Filter Set Topology
open scoped ENNReal

open Drum hiding cap
open Stretch

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} [IsFiniteMeasure μ]
  {r : Y → ℝ} {w : ℝ → ℝ} {m : ℕ} {k : ℝ}

/-- Momentum and height can be integrated in either order. The absolute
integral in height is exactly the convex weight. -/
theorem Law.phase_integrable (h : Law μ r w) (hk : 0 < k) (m : ℕ) :
    Integrable (Function.uncurry (fun (ξ : Euc m) (y : Y) =>
      √(k^2 - kinetic ξ / (r y)^2))) (volume.prod μ) := by
  rw [integrable_prod_iff]
  · constructor
    · exact Eventually.of_forall fun ξ => h.column (t := kinetic ξ) hk (sq_nonneg ‖ξ‖)
    · simp only [Function.uncurry, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact (h.weight hk).integrable m
  · have hr : AEMeasurable (fun x : Euc m × Y => r x.2) (volume.prod μ) :=
      h.meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    have hf : Measurable (fun x : Euc m × Y => kinetic x.1) := by unfold kinetic; fun_prop
    exact ((aemeasurable_const (b := k^2)).sub (hf.aemeasurable.div
      (hr.pow_const 2))).sqrt.aestronglyMeasurable

theorem momentum_scale (m : ℕ) (k : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    (∫ ξ : Euc m, √(k^2 - kinetic ξ / ρ^2)) =
      ρ^m * ∫ ξ : Euc m, powerWeight k 1 (kinetic ξ) := by
  have he : (fun ξ : Euc m => √(k^2 - kinetic ξ / ρ^2)) =
      (fun ξ => powerWeight k 1 (kinetic (ρ⁻¹ • ξ))) := by
    funext ξ
    rw [power_sqrt, pow_one, kinetic, kinetic, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hρ), inv_mul_eq_div, div_pow]
  rw [he]
  simpa only [finrank_euclideanSpace_fin, abs_of_pos (pow_pos hρ m), smul_eq_mul] using
    Measure.integral_comp_inv_smul volume (fun ξ : Euc m => powerWeight k 1 (kinetic ξ)) ρ

theorem Law.phase (h : Law μ r w) (hk : 0 < k) (K : Stretch.Domain m) :
    c 1 * (cap K * ∫ ξ : Euc m, average μ r k (kinetic ξ)) =
      c (m+1) * ((∫ y, (r y)^m ∂μ) * vol K) * k^(m+1) := by
  have he : (∫ ξ : Euc m, average μ r k (kinetic ξ)) =
      (∫ y, (r y)^m ∂μ) * ∫ ξ : Euc m, powerWeight k 1 (kinetic ξ) := by
    refine (integral_integral_swap (h.phase_integrable hk m)).trans ?_
    rw [← integral_mul_const]
    apply integral_congr_ae
    filter_upwards [h.range] with y hy
    exact momentum_scale _ _ hy.1
  rw [he, cap]
  have hπ := Real.pi_pos
  field_simp
  linear_combination (vol K * ∫ y, (r y)^m ∂μ) * (power_integral m one_pos k hk).2

/-- Exact strict semiclassical comparison for the averaged finite mode sum. -/
theorem Law.compare (h : Law μ r w) (hmass : 0 < μ.real univ)
    (hm : 0 < m) {K : Stretch.Domain m} (hK : IsBoundedPosOpen K)
    (hk : 0 < k) (S : Finset ℕ) :
    c 1 * (∑ i ∈ S, average μ r k (dirichletEig0 K i)) <
      c (m+1) * ((∫ y, (r y)^m ∂μ) * vol K) * k^(m+1) := by
  rw [← h.phase hk K]
  exact mul_lt_mul_of_pos_left (h.strict hmass hm hK hk S) (c_pos 1)

end Stacks.Abel
end
