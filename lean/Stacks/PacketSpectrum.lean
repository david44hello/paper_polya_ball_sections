-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PacketRoute

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.FreeWave Stacks.Edges Stacks.Patch.Spectrum
open scoped RealInnerProductSpace FourierTransform
namespace Stacks.Packets
variable {d : ℕ} {D : Set (Euc d)} {k : ℝ} (S : Patch.Spectrum D k)
    {v : Euc d → ℝ} {f : ℝ → ℝ} {a : ℝ}

open scoped ComplexConjugate

theorem start_neg (v : Euc d → ℝ) (ξ : Euc d) :
    FreeWave.start v (-ξ) = conj (FreeWave.start v ξ) := by
  rw [conj_start,FreeWave.start,Real.fourier_eq']
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [toC,phase,inner_neg_right,real_inner_comm x ξ,smul_eq_mul]
  push_cast
  ring_nf

theorem pulse_pair (hv : v ∈ testFunctions univ) (p ξ : Euc d) :
    ‖FreeWave.start (pulse v p 0) ξ‖^2 + ‖FreeWave.start (pulse v p (π/2)) ξ‖^2 =
    (‖FreeWave.start v (ξ-p)‖^2 + ‖FreeWave.start v (ξ-(-p))‖^2)/2 := by
  have h₀ : factor 0 = 1 := by simp [factor]
  have hp : factor (π/2) = Complex.I := by
    unfold factor
    push_cast
    exact Complex.exp_pi_div_two_mul_I
  have hn : factor (-(π/2)) = -Complex.I := by
    unfold factor
    push_cast
    rw [← neg_div]
    exact Complex.exp_neg_pi_div_two_mul_I
  rw [pulse_ft hv,pulse_ft hv,hp,hn,neg_zero,h₀,one_mul,one_mul,neg_mul,← sub_eq_add_neg,
    ← mul_sub,norm_div,norm_div,norm_mul,Complex.norm_I,one_mul,Complex.norm_ofNat]
  linarith only [parallelogram_law_with_norm ℂ (FreeWave.start v (ξ-p))
    (FreeWave.start v (ξ-(-p)))]

theorem free_test_int (hv : v ∈ testFunctions univ) (hf : Edges.Test f a) (hr : Rapid f)
    (p : Euc d) :
    Integrable (fun ξ => f (FreeWave.freq ξ) * ‖FreeWave.start v (ξ-p)‖ ^ 2) := by
  obtain ⟨C,hC⟩ := hf.decay hr 0
  simp only [pow_zero,one_mul] at hC
  have hc : Continuous (fun ξ : Euc d => f (FreeWave.freq ξ)) :=
    hf.cont.comp (by unfold FreeWave.freq;fun_prop)
  exact ((start_sq hv).comp_sub_right p).bdd_mul (c := C) hc.aestronglyMeasurable
    (.of_forall fun ξ => by rw [Real.norm_eq_abs];exact hC _)

theorem free_response (hv : v ∈ testFunctions univ) (hf : Edges.Test f a) (hr : Rapid f)
    (p : Euc d) :
    freeResponse v f p = ∫ ξ, f (FreeWave.freq (ξ+p)) * ‖FreeWave.start v ξ‖^2 := by
  let g := fun z ξ => f (FreeWave.freq ξ) * ‖FreeWave.start v (ξ-z)‖ ^ 2
  have hi (z) : Integrable (g z) := free_test_int hv hf hr z
  have he : (∫ ξ, g (-p) ξ) = ∫ ξ, g p ξ := by
    rw [← integral_neg_eq_self (g (-p))]
    refine integral_congr_ae (.of_forall fun ξ => ?_)
    dsimp only [g,FreeWave.freq]
    rw [norm_neg,show -ξ - -p = -(ξ-p) from by abel,start_neg,Complex.norm_conj]
  have hm {u : Euc d → ℝ} (hu : u ∈ testFunctions univ) :
      Integrable (fun ξ => f (FreeWave.freq ξ) * ‖FreeWave.start u ξ‖ ^ 2) := by
    simpa only [sub_zero] using free_test_int hu hf hr 0
  rw [freeResponse,freeForm,freeForm,← integral_add (hm (pulse_test hv _ _))
    (hm (pulse_test hv _ _))]
  calc
    _ = ∫ ξ, (g p ξ + g (-p) ξ)/2 := by
      refine integral_congr_ae (.of_forall fun ξ => ?_)
      dsimp only [g]
      rw [← mul_add,pulse_pair hv]
      ring
    _ = ∫ ξ, g p ξ := by rw [integral_div,integral_add (hi p) (hi (-p)),he];ring
    _ = _ := by
      rw [← integral_add_right_eq_self (g p) p]
      simp only [g,add_sub_cancel_right]

end Stacks.Packets
