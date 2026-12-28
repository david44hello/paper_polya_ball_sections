-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PacketResponse
public import Stacks.PacketLast

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.FreeWave Stacks.Edges Stacks.Patch.Spectrum
open scoped RealInnerProductSpace FourierTransform
namespace Stacks.Packets
variable {d : ℕ} {D : Set (Euc d)} {k : ℝ} (S : Patch.Spectrum D k)
    {v : Euc d → ℝ} {f : ℝ → ℝ} {a : ℝ}

def echo (v : Euc d → ℝ) (t : ℝ) :=
  correlation S v v (angle D (2*π*t))

theorem echo_bound (hv : v ∈ testFunctions univ) (t : ℝ) :
    |echo S v t| ≤ ∫ x, v x ^ 2 := by
  have h : MemLp v 2 := hv.1.continuous.memLp_of_hasCompactSupport hv.2.1
  refine (estimate S h h _).trans ?_
  rw [← sq,Real.sqrt_sq (integral_nonneg fun _ => sq_nonneg _)]
  exact setIntegral_le_integral h.integrable_sq (.of_forall fun _ => sq_nonneg _)

theorem echo_eq (v : Euc d → ℝ) (t : ℝ) :
    echo S v t = ∑' j, Real.cos (2*π*t*root D j) * project S v j ^ 2 := by
  refine tsum_congr fun j => ?_
  rw [angle,root,mul_comm (Real.sqrt _),sq,mul_assoc]

theorem echo_measurable (v : Euc d → ℝ) : Measurable (echo S v) := by
  simp_rw [show echo S v = _ from funext (echo_eq S v)]
  exact Measurable.tsum fun j => by fun_prop

theorem form_time (hv : v ∈ testFunctions univ) (hf : Edges.Test f a) (hr : Rapid f) :
    form S v f = ∫ t, weight f t * echo S v t := by
  have hw := (time_data hf hr).2.1
  let g := fun j t => weight f t * Real.cos (2*π*t*root D j) * project S v j ^ 2
  have h (j : ℕ) : Integrable (fun t => weight f t * Real.cos (2*π*t*root D j)) :=
    hw.mul_bdd (c := 1) (by fun_prop) (.of_forall fun t => by
      rw [Real.norm_eq_abs];exact Real.abs_cos_le_one _)
  have hi (j) : Integrable (g j) := (h j).mul_const _
  have hs : Summable (fun j => ∫ t, ‖g j t‖) := by
    have hm := finite_energy S
      (show MemLp v 2 from hv.1.continuous.memLp_of_hasCompactSupport hv.2.1)
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      (fun j => ?_) (hm.mul_left (∫ t, ‖weight f t‖))
    rw [← integral_mul_const]
    refine integral_mono (hi j).norm (hw.norm.mul_const _) fun t => ?_
    dsimp only [g]
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg (project S v j)),Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)) (sq_nonneg _)
  have he (t) : weight f t * echo S v t = ∑' j, g j t := by
    rw [echo_eq,← tsum_mul_left]
    exact tsum_congr fun _ => (mul_assoc _ _ _).symm
  simp_rw [he]
  rw [← integral_tsum_of_summable_integral_norm hi hs]
  refine tsum_congr fun j => ?_
  dsimp only [g]
  rw [integral_mul_const,reconstruct hf hr]

end Stacks.Packets
