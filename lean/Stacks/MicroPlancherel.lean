-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.MicroJump
public import Drum.Proofs.AxialReal

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Packets Stacks.Billiard Metric
open scoped ContDiff RealInnerProductSpace FourierTransform
namespace Stacks.Micro
variable {d : ℕ} {E : Set (Euc d)} {r C : ℝ}
    {A R : ℕ → ℝ} {μ : Measure (Phase d)} {ν : Measure (Impact d)}
    {P Q : ℕ → (ℝ → ℝ) → ℝ → ℝ}
    {F : MovingFrame d} {g q : ℕ → ℝ → Euc d → ℂ} {φ : ℕ → ℕ}

open Drum.Axial
open scoped ComplexConjugate

variable {u : Euc d → ℂ} {β : Euc d → ℝ} {a h l : ℝ}

/-- Quadratic form of the multiplier β(h D) with D = −i∇.
The L² Fourier transform uses cycles per unit length. -/
def Multiplier (h : ℝ) (β : Euc d → ℝ) (u : Euc d → ℂ) (a : ℝ) :=
  ∃ v w : CSpace d, Integrable u ∧ (v : Euc d → ℂ) =ᵐ[volume] u ∧
    (∀ᵐ p, (𝓕 w : CSpace d) p = (β (h • ((2*π) • p)):ℂ) * (𝓕 v : CSpace d) p) ∧
    a = (inner ℂ v w).re

theorem spatial_norms (hi : Integrable u) (hp : MemLp u 2) :
    Integrable (fun x => ‖u x‖^2) ∧ Integrable (fun p => ‖𝓕 u p‖^2) := by
  have hf : MemLp (𝓕 u) 2 :=
    (Lp.memLp (𝓕 (hp.toLp u) : CSpace d)).ae_eq (fourier_raw hi hp.coeFn_toLp)
  exact ⟨hp.norm.integrable_sq,hf.norm.integrable_sq⟩

theorem weighted_norm (hi : Integrable u) (hp : MemLp u 2) (hb : Weight β) (l : ℝ) :
    Integrable (fun p => β (l⁻¹ • p) * ‖𝓕 u p‖^2) := by
  refine (spatial_norms hi hp).2.bdd_mul (c := 1)
    (hb.1.continuous.comp (show Continuous (fun p : Euc d => l⁻¹ • p) by fun_prop)).aestronglyMeasurable ?_
  exact .of_forall fun p => by
    rw [Real.norm_of_nonneg (hb.2.2 _).1]
    exact (hb.2.2 _).2

theorem Multiplier.form (hm : Multiplier (2*π*l)⁻¹ β u a) (hb : Weight β) :
    Integrable (fun p => β (l⁻¹ • p) * ‖𝓕 u p‖^2) ∧ a = readBand u l β := by
  obtain ⟨v,w,hi,hu,hw,rfl⟩ := hm
  refine ⟨weighted_norm hi ((Lp.memLp _).ae_eq hu) hb l,?_⟩
  have he : inner ℂ v w = (readBand u l β : ℂ) := by
    rw [← Lp.inner_fourier_eq v w,L2.inner_def,readBand,← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [hw,fourier_raw hi hu] with p hp hq
    rw [RCLike.inner_apply,hp,hq,smul_smul,show (2*π*l)⁻¹ * (2*π) = l⁻¹ by
      rw [mul_inv_rev, mul_assoc,inv_mul_cancel₀ (by positivity : 2*π ≠ 0),mul_one],
      mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_mul]
  rw [he,Complex.ofReal_re]

end Stacks.Micro
