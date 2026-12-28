-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.MicroCalculus

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Packets Stacks.Billiard Metric
open scoped ContDiff RealInnerProductSpace FourierTransform
namespace Stacks.Micro
variable {d : ℕ} {E : Set (Euc d)} {r C : ℝ}
    {A R : ℕ → ℝ} {μ : Measure (Phase d)} {ν : Measure (Impact d)}
    {P Q : ℕ → (ℝ → ℝ) → ℝ → ℝ}
    {F : MovingFrame d} {g q : ℕ → ℝ → Euc d → ℂ} {φ : ℕ → ℕ}

variable {I : Finset ℕ} {L : ℕ → ℝ} {u z : ℕ → Euc d → ℝ}
    {v w : Euc d → ℝ} {a M : ℝ} {ψ : ℝ → ℝ} {σ : Measure (Euc d)}

def localizedFT (ψ : ℝ → ℝ) (a : ℝ) (U : ℝ → Euc d → ℂ) (τ : ℝ) (x : Euc d) :=
  ∫ t : ℝ, Complex.exp ((-(a*τ*t):ℝ) * Complex.I) * (ψ t : ℂ) * U t x

def pulseSum (I : Finset ℕ) (L : ℕ → ℝ) (u z : ℕ → Euc d → ℝ) (t : ℝ) :=
  pair (oscillate I L u t) (oscillate I L z t)

theorem pulseSum_eq (t : ℝ) (x : Euc d) :
    pulseSum I L u z t x = ∑ i ∈ I, (Real.cos (L i*t):ℂ) * pair (u i) (z i) x := by
  simp only [pulseSum,pair,oscillate,Complex.ofReal_sum,Complex.ofReal_mul,
    Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem localizedFT_sum (h : Weight ψ) (a τ : ℝ) (x : Euc d) :
    localizedFT ψ a (pulseSum I L u z) τ x =
      ∑ i ∈ I, toneFT ψ a (L i) τ * pair (u i) (z i) x := by
  let k := fun t : ℝ => Complex.exp ((-(a*τ*t):ℝ) * Complex.I) * (ψ t : ℂ)
  have hi (i : ℕ) : Integrable (fun t => k t * (Real.cos (L i*t) : ℂ)) := by
    have hc : Continuous (fun t => k t * (Real.cos (L i*t) : ℂ)) := by
      have := h.1.continuous
      unfold k
      fun_prop
    apply hc.integrable_of_hasCompactSupport
    exact HasCompactSupport.mul_right (HasCompactSupport.mul_left
      (h.2.1.comp_left (g := Complex.ofReal) Complex.ofReal_zero))
  simp only [localizedFT,pulseSum_eq,Finset.mul_sum,← mul_assoc]
  rw [integral_finsetSum _ (fun i _ => (hi i).mul_const (pair (u i) (z i) x))]
  exact Finset.sum_congr rfl fun i _ => integral_mul_const _ _

theorem paired_controls (b : ℕ → ℂ) (x : Euc d) :
    ‖∑ i ∈ I, b i * pair (u i) (z i) x‖^2 ≤
      2 * ((linear I (fun i => (b i).re) u x ^ 2 + linear I (fun i => (b i).re) z x ^ 2) +
        (linear I (fun i => (b i).im) u x ^ 2 + linear I (fun i => (b i).im) z x ^ 2)) := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [pair,Complex.re_sum,Complex.im_sum,Complex.mul_re,Complex.mul_im,Complex.sub_re,
    Complex.sub_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,one_mul,
    zero_sub,zero_add,mul_zero,sub_zero,mul_neg,sub_neg_eq_add,Finset.sum_add_distrib,Finset.sum_neg_distrib]
  unfold linear
  generalize (∑ i ∈ I, (b i).re * u i x) = p
  generalize (∑ i ∈ I, (b i).re * z i x) = q
  generalize (∑ i ∈ I, (b i).im * u i x) = s
  generalize (∑ i ∈ I, (b i).im * z i x) = t
  nlinarith only [sq_nonneg (p-t),sq_nonneg (q+s)]

end Stacks.Micro
