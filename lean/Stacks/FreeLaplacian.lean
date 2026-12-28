-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.FreeMoments

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real
open scoped RealInnerProductSpace FourierTransform ContDiff

namespace Stacks.FreeWave
variable {d : ℕ} {g : Euc d → ℂ}

def freq (ξ : Euc d) := 2*π*‖ξ‖

def negate (g : Euc d → ℂ) (ξ) := (-(↑(freq ξ) : ℂ)^2) * g ξ

theorem sum_diff (g : Euc d → ℂ) (ξ : Euc d) :
    ∑ i : Fin d, diff i (diff i g) ξ = negate g ξ := by
  have he (i : Fin d) : diff i (diff i g) ξ =
      -((2*π : ℝ) : ℂ)^2 * (ξ i : ℂ)^2 * g ξ := by
    rw [diff,diff,symbol,← mul_assoc,← sq,mul_pow,Complex.I_sq]
    push_cast
    ring
  simp_rw [he,← Finset.sum_mul,← Finset.mul_sum]
  unfold negate freq
  rw [← Complex.ofReal_pow (2 * π * ‖ξ‖),mul_pow (2*π), EuclideanSpace.real_norm_sq_eq]
  push_cast
  ring

theorem Moments.laplacian (hg : Moments g) (x : Euc d) :
    (∑ i : Fin d, pd i (pd i (value g)) x) = value (negate g) x := by
  simp_rw [hg.pd_eq,fun i => (hg.differentiate i).pd_eq i,value,inverse]
  have hi (i : Fin d) : Integrable (fun ξ => phase x ξ * diff i (diff i g) ξ) :=
    integrable ((hg.differentiate i).differentiate i).int _
  rw [← Complex.re_sum,← integral_finsetSum _ (fun i _ => hi i)]
  simp_rw [← Finset.mul_sum,sum_diff]

def times (u : Euc d → ℝ) (g : Euc d → ℂ) (ξ) := (u ξ : ℂ) * g ξ

theorem Moments.times (hg : Moments g) {u : Euc d → ℝ} (hu : Continuous u)
    (n : ℕ) (h : ∀ ξ, |u ξ| ≤ freq ξ ^ n) : Moments (FreeWave.times u g) := by
  have ht : Continuous (FreeWave.times u g) :=
    (Complex.continuous_ofReal.comp hu).mul hg.cont
  refine ⟨ht,fun j => ?_⟩
  refine ((hg.all (j+n)).const_mul ((2*π)^n)).mono' (by fun_prop) (.of_forall fun ξ => ?_)
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖ξ‖^j * ‖FreeWave.times u g ξ‖),
    FreeWave.times,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h ξ)
    (norm_nonneg _)) (by positivity : 0 ≤ ‖ξ‖^j)).trans_eq ?_
  rw [freq,mul_pow,pow_add]
  ring

def cosine (t : ℝ) (ξ : Euc d) := Real.cos (freq ξ * t)
def sine (t : ℝ) (ξ : Euc d) := -Real.sin (freq ξ * t) * freq ξ
def accel (t : ℝ) (ξ : Euc d) := -Real.cos (freq ξ * t) * (freq ξ)^2

theorem cosine_bound (t : ℝ) (ξ : Euc d) : |cosine t ξ| ≤ freq ξ ^ 0 := by
  rw [pow_zero]; exact Real.abs_cos_le_one _

theorem sine_bound (t : ℝ) (ξ : Euc d) : |sine t ξ| ≤ freq ξ ^ 1 := by
  have hp : 0 ≤ freq ξ := by unfold freq;positivity
  rw [sine,abs_mul,abs_neg,abs_of_nonneg hp,pow_one]
  exact mul_le_of_le_one_left hp (Real.abs_sin_le_one _)

theorem accel_bound (t : ℝ) (ξ : Euc d) : |accel t ξ| ≤ freq ξ ^ 2 := by
  rw [accel,abs_mul,abs_neg,abs_pow,sq_abs]
  exact mul_le_of_le_one_left (sq_nonneg _) (Real.abs_cos_le_one _)

def wave (g : Euc d → ℂ) (t : ℝ) := value (times (cosine t) g)

theorem wave_eq (g : Euc d → ℂ) (t : ℝ) (x : Euc d) :
    wave g t x = (evolve g t x).re := by
  simp only [wave,value,evolve,mul_right_comm (2*π) t]
  rfl

theorem Moments.wave_smooth (hg : Moments g) (t : ℝ) : ContDiff ℝ ∞ (wave g t) :=
  Complex.reCLM.contDiff.comp (hg.times (by unfold cosine freq;fun_prop) 0 (cosine_bound t)).smooth

theorem Moments.wave_lap (hg : Moments g) (t : ℝ) (x : Euc d) :
    ∑ i : Fin d, pd i (pd i (wave g t)) x = value (FreeWave.times (accel t) g) x := by
  rw [wave,(hg.times (by unfold cosine freq;fun_prop) 0 (cosine_bound t)).laplacian]
  congr 2
  funext ξ
  simp only [negate,FreeWave.times,cosine,accel,Complex.ofReal_mul,Complex.ofReal_neg,
    Complex.ofReal_pow]
  ring

end Stacks.FreeWave
