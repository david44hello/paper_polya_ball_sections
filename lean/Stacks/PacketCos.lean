-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PacketModulated
public import Stacks.PacketWave

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.FreeWave
open scoped RealInnerProductSpace FourierTransform ContDiff
namespace Stacks.Packets
variable {d : ℕ} {v : Euc d → ℝ} {D : Set (Euc d)}

def pulse (v : Euc d → ℝ) (p : Euc d) (b : ℝ) (x : Euc d) :=
  Real.cos (2*π*⟪p,x⟫ + b) * v x

theorem pulse_test (hv : v ∈ testFunctions D) (p : Euc d) (b : ℝ) :
    pulse v p b ∈ testFunctions D :=
  ⟨(show ContDiff ℝ ∞ (fun x => Real.cos (2*π*⟪p,x⟫ + b)) from
      ((contDiff_const.mul (innerSL ℝ p).contDiff).add contDiff_const).cos).mul hv.1,
    hv.2.1.mul_left (f := fun x => Real.cos (2*π*⟪p,x⟫ + b)),
    tsupport_mul_subset_right.trans hv.2.2⟩

def factor (b : ℝ) := Complex.exp (b * Complex.I)

private theorem pulse_eq (x p : Euc d) (b : ℝ) :
    toC (pulse v p b) x =
    (factor b * modulated p (toC v) x + factor (-b) * modulated (-p) (toC v) x)/2 := by
  simp only [pulse,toC,modulated,phase,factor,inner_neg_left,Complex.ofReal_mul,
    Complex.ofReal_neg,Complex.ofReal_cos,Complex.cos,Complex.ofReal_add]
  rw [add_mul,Complex.exp_add,neg_add,add_mul,Complex.exp_add]
  ring_nf

private theorem ft_add_half {f g : Euc d → ℂ} (hf : Integrable f) (hg : Integrable g)
    (a b : ℂ) (ξ : Euc d) :
    𝓕 (fun x => (a * f x + b * g x)/2) ξ = (a * 𝓕 f ξ + b * 𝓕 g ξ)/2 := by
  let m (x : Euc d) := Complex.exp ((-2 * π * ⟪x, ξ⟫ : ℝ) * Complex.I)
  have hi {u : Euc d → ℂ} (hu : Integrable u) (c : ℂ) :
      Integrable (fun x => c * (m x * u x)) :=
    (hu.bdd_mul (c := 1) (f := m) (by unfold m;fun_prop)
      (.of_forall fun _ => (Complex.norm_exp_ofReal_mul_I _).le)).const_mul _
  simp only [Real.fourier_eq',smul_eq_mul]
  rw [← integral_const_mul,← integral_const_mul,← integral_add (hi hf _) (hi hg _),← integral_div]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only [m]
  ring

theorem pulse_ft (hv : v ∈ testFunctions D) (p ξ : Euc d) (b : ℝ) :
    FreeWave.start (pulse v p b) ξ =
      (factor b * FreeWave.start v (ξ-p) + factor (-b) * FreeWave.start v (ξ-(-p)))/2 := by
  have hi (u : Euc d) : Integrable (modulated u (toC v)) :=
    (input_int hv).bdd_mul (c := 1) (f := fun x => phase x u)
      (by unfold phase;fun_prop) (.of_forall fun x => (phase_unit x u).le)
  rw [FreeWave.start,show toC (pulse v p b) = _ from funext fun x => pulse_eq (v := v) x p b,
    ft_add_half (hi p) (hi (-p)),mod_transform,mod_transform]
  rfl

theorem pulse_energy (hv : v ∈ testFunctions D) (p ξ : Euc d) (b : ℝ) :
    ‖FreeWave.start (pulse v p b) ξ‖^2 ≤ ‖FreeWave.start v (ξ-p)‖^2 + ‖FreeWave.start v (ξ-(-p))‖^2 := by
  rw [pulse_ft hv,norm_div,Complex.norm_ofNat]
  have h := norm_add_le (factor b * FreeWave.start v (ξ-p)) (factor (-b) * FreeWave.start v (ξ-(-p)))
  simp only [norm_mul,factor,Complex.norm_exp_ofReal_mul_I,one_mul] at h
  have he := pow_le_pow_left₀ (norm_nonneg _) h 2
  unfold factor
  linarith only [he,sq_nonneg (‖FreeWave.start v (ξ-p)‖ - ‖FreeWave.start v (ξ-(-p))‖),
    sq_nonneg ‖FreeWave.start v (ξ-p)‖,sq_nonneg ‖FreeWave.start v (ξ-(-p))‖]

end Stacks.Packets
