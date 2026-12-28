-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.MicroTimeMass

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Packets Stacks.Billiard Metric
open scoped ContDiff RealInnerProductSpace FourierTransform
namespace Stacks.Micro
variable {d : ℕ} {E : Set (Euc d)} {r : ℝ}

variable {A : ℕ → ℝ} {μ : Measure (Phase d)} {ν : Measure (Impact d)}
    {P : ℕ → (ℝ → ℝ) → ℝ → ℝ}

/-- Every open temporal frequency window around a support point
records positive local Fourier energy, including the scaled boundary
trace when testing the boundary measure. -/
def Visible (P : ℕ → (ℝ → ℝ) → ℝ → ℝ) (t τ : ℝ) :=
  ∀ ψ : ℝ → ℝ, Weight ψ → ψ t = 1 → ∀ δ : ℝ, 0 < δ →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ j in atTop, c ≤ ∫ s in ball τ δ, P j ψ s

theorem Visible.shell {t τ : ℝ} (h : Visible P t τ) (ht : ThinTime P) : |τ| ∈ Icc (1/2:ℝ) 2 := by
  obtain ⟨ψ,hψ,h₁,_⟩ := point_weight t zero_lt_one
  by_contra hn
  obtain ⟨δ,hδ,hz⟩ := ht ψ hψ τ hn
  obtain ⟨c,hc,hp⟩ := h ψ hψ h₁ δ hδ
  exact hc.not_ge (ge_of_tendsto hz hp)

def symbol (z : Phase d) := ‖z.1.2.2‖^2 - z.2^2

def CharTest (μ : Measure (Phase d)) :=
  ∀ f : Phase d → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
    (∫ z, f z * symbol z ∂μ) = 0

theorem characteristic (hμ : IsLocallyFiniteMeasure μ) (h : CharTest μ)
    (z : Phase d) (hz : z ∈ μ.support) : ‖z.1.2.2‖ = |z.2| := by
  letI : IsLocallyFiniteMeasure μ := hμ
  have hs : ContDiff ℝ ∞ (symbol (d := d)) :=
    ((contDiff_fst.snd.snd).norm_sq ℝ).sub (contDiff_snd.pow 2)
  obtain ⟨f,hf,h₁,_⟩ := point_weight z zero_lt_one
  let g := fun y => f y * symbol y * symbol y
  have hc : Continuous g := (hf.1.continuous.mul hs.continuous).mul hs.continuous
  have hi : Integrable g μ :=
    hc.integrable_of_hasCompactSupport (hf.2.1.mul_right.mul_right)
  have he : (∫ y, g y ∂μ) = 0 := h _ (hf.1.mul hs) hf.2.1.mul_right
  have hn : 0 ≤ g := fun y => by
    unfold g
    rw [mul_assoc,← sq]
    exact mul_nonneg (hf.2.2 _).1 (sq_nonneg _)
  have hg : g z = 0 := by
    by_contra h'
    have hp := (integral_pos_iff_support_of_nonneg hn hi).mpr
      ((Measure.mem_support_iff_forall z).mp hz _
        (hc.continuousAt.eventually (isOpen_compl_singleton.mem_nhds h')))
    exact hp.ne' he
  simp only [g,h₁,one_mul,mul_self_eq_zero] at hg
  rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _),sq_abs]
  exact sub_eq_zero.mp hg

end Stacks.Micro
