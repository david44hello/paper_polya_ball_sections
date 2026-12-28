-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.MicroGap

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Packets Stacks.FreeWave Metric
open scoped ContDiff RealInnerProductSpace FourierTransform
namespace Stacks.Micro
variable {d : ℕ} {D : Set (Euc d)} {k : ℝ} (S : Patch.Spectrum D k)
    {v : Euc d → ℝ} {w : Euc d} {A : ℝ}

open scoped ComplexConjugate

def pair (u z : Euc d → ℝ) (x : Euc d) : ℂ :=
  (u x : ℂ) - Complex.I * (z x : ℂ)

def signal (A : ℝ) (v : Euc d → ℝ) (p : Euc d) (t : ℝ) :=
  pair (part S A (pulse v p 0) t) (part S A (pulse v p (π/2)) t)

def probe (v : Euc d → ℝ) (g : Euc d → ℂ) (p : Euc d) :=
  𝓕 (fun x => (v x : ℂ) * g x) p

theorem pair_sq (u z : Euc d → ℝ) (x : Euc d) :
    ‖pair u z x‖^2 = u x^2 + z x^2 := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp [pair,sq]

theorem pulse_complex (v : Euc d → ℝ) (p : Euc d) :
    pair (pulse v p 0) (pulse v p (π/2)) = modulated p (toC v) := by
  funext x
  simp [pair,pulse,Real.cos_add_pi_div_two,modulated,phase,toC,Complex.exp_mul_I]
  <;> ring

theorem pair_lp {u z : Euc d → ℝ} (hu : MemLp u 2) (hz : MemLp z 2) :
    MemLp (pair u z) 2 := by
  exact (hu.ofReal (K := ℂ)).sub ((hz.ofReal (K := ℂ)).const_mul Complex.I)

theorem pair_mass {u z : Euc d → ℝ} (hu : MemLp u 2) (hz : MemLp z 2) :
    (∫ x, ‖pair u z x‖^2) = mass u + mass z := by
  simp_rw [pair_sq]
  exact integral_add hu.integrable_sq hz.integrable_sq

theorem probe_re (hv : MemLp v 2) {u z : Euc d → ℝ} (hu : MemLp u 2) (hz : MemLp z 2)
    (p : Euc d) :
    (probe v (pair u z) p).re = (∫ x, u x * pulse v p 0 x) + ∫ x, z x * pulse v p (π/2) x := by
  let G := fun x => (v x : ℂ) * pair u z x
  have hc : MemLp (fun x => (v x : ℂ)) 2 := hv.ofReal
  have hi : Integrable G := hc.integrable_mul (pair_lp hu hz)
  have hp (b : ℝ) : MemLp (pulse v p b) 2 := hv.mono
    ((show Continuous (fun x => Real.cos (2*π*⟪p,x⟫+b)) by fun_prop).aestronglyMeasurable.mul hv.aestronglyMeasurable)
    (.of_forall fun x => by
      rw [pulse,norm_mul,Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _))
  have hq : Integrable (fun x => u x * pulse v p 0 x) := hu.integrable_mul (hp 0)
  have hr : Integrable (fun x => z x * pulse v p (π/2) x) := hz.integrable_mul (hp _)
  have he : probe v (pair u z) p = ∫ x, phase x (-p) * G x := by
    rw [probe,Real.fourier_eq']
    exact integral_congr_ae (.of_forall fun x => by
      simp [phase,G,inner_neg_left,real_inner_comm x p,smul_eq_mul])
  have hs : Integrable (fun x => phase x (-p) * G x) := hi.bdd_mul (c := 1)
    (by unfold phase;fun_prop) (.of_forall fun x => (phase_unit x _).le)
  rw [he,← integral_add hq hr]
  refine (integral_re hs).symm.trans ?_
  refine integral_congr_ae (.of_forall fun x => ?_)
  change (phase x (-p) * G x).re = u x * pulse v p 0 x + z x * pulse v p (π/2) x
  simp only [phase,G,pair,pulse,Real.cos_add_pi_div_two,Complex.exp_ofReal_mul_I,inner_neg_left]
  simp only [Complex.mul_re,Complex.add_re,Complex.sub_re,
    Complex.mul_im,Complex.add_im,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,add_zero,mul_neg,Real.cos_neg,Real.sin_neg]
  ring

end Stacks.Micro
