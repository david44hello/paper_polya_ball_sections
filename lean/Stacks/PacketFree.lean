-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PacketDensity

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.FreeWave Stacks.Edges Stacks.Patch.Spectrum
open scoped RealInnerProductSpace FourierTransform
namespace Stacks.Packets
variable {d : ℕ} {D : Set (Euc d)} {k : ℝ} (S : Patch.Spectrum D k)
    {v : Euc d → ℝ} {f : ℝ → ℝ} {a : ℝ}

def freeForm (v : Euc d → ℝ) (f : ℝ → ℝ) :=
  ∫ ξ, f (FreeWave.freq ξ) * ‖FreeWave.start v ξ‖ ^ 2

def freeEcho (v : Euc d → ℝ) (t : ℝ) :=
  freeForm v (fun s => Real.cos (s*(2*π*t)))

theorem free_echo (hv : v ∈ testFunctions univ) (t : ℝ) :
    freeEcho v t = ∫ x, v x * wave (FreeWave.start v) (2*π*t) x := by
  symm
  exact density hv (m := cosine (2*π*t)) (by unfold cosine FreeWave.freq;fun_prop)
    (C := 1) (fun ξ => Real.abs_cos_le_one _)

theorem free_echo_bound (hv : v ∈ testFunctions univ) (t : ℝ) :
    |freeEcho v t| ≤ ∫ x, v x ^ 2 := by
  rw [freeEcho,freeForm,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (start_sq hv) (.of_forall fun ξ => ?_)).trans_eq ?_
  · rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg ‖FreeWave.start v ξ‖)]
    exact mul_le_of_le_one_left (sq_nonneg _) (Real.abs_cos_le_one _)
  refine (plancherel_core (input_int hv) (toC_memLp hv)).2.trans ?_
  simp only [toC,Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem free_echo_cont (hv : v ∈ testFunctions univ) : Continuous (freeEcho v) := by
  unfold freeEcho freeForm
  have hc := (start_moments hv).cont
  refine continuous_of_dominated (bound := fun ξ => ‖FreeWave.start v ξ‖^2)
    (fun t => by unfold FreeWave.freq;fun_prop) (fun t => .of_forall fun ξ => ?_) (start_sq hv)
    (.of_forall fun ξ => by fun_prop)
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg ‖FreeWave.start v ξ‖)]
  exact mul_le_of_le_one_left (sq_nonneg _) (Real.abs_cos_le_one _)

theorem free_form_time (hv : v ∈ testFunctions univ) (hf : Edges.Test f a) (hr : Rapid f) :
    freeForm v f = ∫ t, weight f t * freeEcho v t := by
  have hi := hv.1.continuous.integrable_of_hasCompactSupport (μ := volume) hv.2.1
  have h := mean_pair (start_moments hv) hf hr hi 1
  simp only [filterWave,mul_one,one_mul,← free_echo hv] at h
  obtain ⟨C,hC⟩ := hf.decay hr 0
  simp only [pow_zero,one_mul] at hC
  exact (density hv (hf.cont.comp (show Continuous (FreeWave.freq (d := d)) from by unfold FreeWave.freq;fun_prop))
    (C := C) (fun ξ => hC _)).symm.trans h

end Stacks.Packets
