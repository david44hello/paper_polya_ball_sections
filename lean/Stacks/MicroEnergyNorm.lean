-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.MicroSourceLaw

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Metric
open scoped ContDiff RealInnerProductSpace FourierTransform
namespace Stacks.Micro
variable {d : ℕ} {ψ : ℝ → ℝ} {A C δ l τ : ℝ}

variable {E : Set (Euc d)} {r : ℝ} {I : Finset ℕ} {L : ℕ → ℝ} {u f : ℕ → Euc d → ℝ}
    {M : ℝ} {Q : (ℕ → ℝ) → ℝ}

/-- Pair the displacement with its negative Laplacian. For zero
Dirichlet data this is the squared gradient norm by Green's formula. -/
def kinetic (I : Finset ℕ) (L : ℕ → ℝ) (u f : ℕ → Euc d → ℝ) (c : ℕ → ℝ) :=
  -(∫ x, linear I c u x * linear I c (imageMode L u f) x)

theorem Component.laplace (H : Component E r A C I L u f) (hA : 1 ≤ A)
    (hl : ∀ i ∈ I, L i ∈ Icc (A/2) (2*A))
    (c : ℕ → ℝ) (hc : ∀ i ∈ I, |c i| ≤ 1) :
    sumPower I c (imageMode L u f) ≤ 34 * C*A^4 := by
  have h₁ (i) (hi : i ∈ I) : |c i * L i^2| ≤ (2*A)^2 := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg (L i))]
    exact (mul_le_of_le_one_left (sq_nonneg _) (hc i hi)).trans
      (pow_le_pow_left₀ (le_trans (by positivity) (hl i hi).1) (hl i hi).2 2)
  have h₂ := (H.weighted (by positivity : 0 < (2*A)^2) _ h₁).1
  have hu : 0 ≤ C := (integral_nonneg fun _ => sq_nonneg _).trans (H.size c hc).1
  have he := mul_le_mul_of_nonneg_left (one_le_pow₀ hA (n := 2)) (mul_nonneg hu (sq_nonneg A))
  have hs : sumPower I c f ≤ C*A^2 := (H.size c hc).2
  linarith only [H.graphNorm c,h₂,he,hs]

theorem Component.energy (H : Component E r A C I L u f) (hA : 1 ≤ A)
    (hl : ∀ i ∈ I, L i ∈ Icc (A/2) (2*A))
    (c : ℕ → ℝ) (hc : ∀ i ∈ I, |c i| ≤ 1) :
    kinetic I L u f c ≤ 35 * C*A^2 := by
  let v := linear I c u
  let z := linear I c (imageMode L u f)
  have hv : MemLp v 2 := linear_lp c H.data
  have hz : MemLp z 2 := linear_lp c H.image
  have hi : Integrable (fun x => -(A^2 * (v x * z x))) :=
    (((show Integrable (fun x => v x*z x) from hv.integrable_mul hz)).const_mul _).neg
  have he : - (A^2 * (∫ x, v x*z x)) ≤
      A^4 * (∫ x, v x^2) + (∫ x, z x^2) := by
    rw [← integral_const_mul,← integral_neg,← integral_const_mul,← integral_add
      (hv.integrable_sq.const_mul _) hz.integrable_sq]
    refine integral_mono hi ((hv.integrable_sq.const_mul _).add hz.integrable_sq) (fun x => ?_)
    dsimp only
    nlinarith only [sq_nonneg (A^2*v x+z x)]
  have h₁ : (∫ x, v x^2) ≤ C := (H.size c hc).1
  have h₂ : (∫ x, z x^2) ≤ 34*C*A^4 := H.laplace hA hl c hc
  have h₃ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ A^4 by positivity)
  change -(∫ x, v x*z x) ≤ _
  apply le_of_mul_le_mul_left _ (by positivity : 0 < A^2)
  have h₀ : 0 ≤ C := (integral_nonneg fun _ => sq_nonneg _).trans h₁
  linarith only [he,h₃,h₂,mul_nonneg h₀ (show 0 ≤ A^4 by positivity)]

end Stacks.Micro
