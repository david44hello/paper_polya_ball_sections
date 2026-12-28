-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.MicroReading

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Metric
open scoped ContDiff RealInnerProductSpace FourierTransform
namespace Stacks.Micro
variable {d : ℕ} {ψ : ℝ → ℝ} {A C δ l τ : ℝ}

variable {E : Set (Euc d)} {r : ℝ} {I : Finset ℕ} {L : ℕ → ℝ} {u f : ℕ → Euc d → ℝ}
    {M : ℝ} {Q : (ℕ → ℝ) → ℝ}

variable {P Q₀ : ℕ → (ℝ → ℝ) → ℝ → ℝ}

theorem TracePair.power_bound {W : Expansion E r A C} (T : TracePair W M)
    (hm : 0 ≤ M) (ha : 1 ≤ A) (ψ : ℝ → ℝ) :
    ∀ τ, ‖T.power ψ τ‖ ≤ (1+2*M) * W.temporalMajorant ψ τ := by
  intro τ
  rw [Real.norm_of_nonneg (T.nonnegative ha _ _)]
  exact T.bound hm ha ψ τ

theorem Visible.compare {t : ℝ} (h : Visible Q₀ t τ)
    (hM : 0 ≤ M) (he : ∀ᶠ j in atTop, ∃ (D : Set (Euc d)) (A : ℝ) (_ : 1 ≤ A)
      (W : Expansion D r A C) (T : TracePair W M),
      P j = W.temporalMajorant ∧ Q₀ j = T.power)
    (hi : ∀ ψ : ℝ → ℝ, Weight ψ → ∀ u b : ℝ, 0 < b →
      ∀ᶠ j in atTop, IntegrableOn (P j ψ) (ball u b)) :
    Visible P t τ := by
  intro ψ hψ h₁ δ hδ
  obtain ⟨c,hc,hu⟩ := h ψ hψ h₁ δ hδ
  refine ⟨c/(1+2*M),by positivity,?_⟩
  filter_upwards [hu,he,hi ψ hψ τ δ hδ] with j hj hh hI
  obtain ⟨D,A,hA,W,T,hp,hq⟩ := hh
  rw [div_le_iff₀' (by positivity : 0 < 1+2*M),← integral_const_mul]
  refine hj.trans ((le_abs_self _).trans ?_)
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hI.const_mul _) (.of_forall fun s => ?_)
  rw [hp,hq]
  exact T.power_bound hM hA _ _

end Stacks.Micro
