-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.MicroEquation

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Packets Stacks.Billiard Metric
open scoped ContDiff RealInnerProductSpace FourierTransform
namespace Stacks.Micro
variable {d : ℕ} {E : Set (Euc d)} {r C : ℝ}
    {A R : ℕ → ℝ} {μ : Measure (Phase d)} {ν : Measure (Impact d)}
    {P Q : ℕ → (ℝ → ℝ) → ℝ → ℝ}
    {F : MovingFrame d} {g q : ℕ → ℝ → Euc d → ℂ} {φ : ℕ → ℕ}

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    {σ : Measure X} {time freq : X → ℝ}

/-- The scalar spectral test in the temporal covariable. Lower
semicontinuity suffices, since one may have discarded the elliptic
part of the boundary measure. No tightness at large tangential
frequency is required. -/
def TemporalTests (σ : Measure X) (time freq : X → ℝ)
    (Q : ℕ → (ℝ → ℝ) → ℝ → ℝ) :=
  ∀ ψ : ℝ → ℝ, Weight ψ → ∀ α : ℝ → ℝ, Weight α →
    Integrable (fun z => ψ (time z)^2 * α (freq z)) σ ∧
    ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      Integrable (Q j ψ) ∧ (∀ s, 0 ≤ Q j ψ s) ∧
      (∫ z, ψ (time z)^2 * α (freq z) ∂σ) ≤ K * (∫ s, α s * Q j ψ s) + ε

private theorem interval_le {α u : ℝ → ℝ} {c δ : ℝ} (hi : Integrable u) (hn : ∀ s, 0 ≤ u s)
    (hα : Weight α) (hs : tsupport α ⊆ ball c δ) :
    (∫ s, α s * u s) ≤ ∫ s in ball c δ, u s := by
  rw [← integral_indicator measurableSet_ball]
  refine integral_mono_of_nonneg (.of_forall fun s => mul_nonneg (hα.2.2 _).1 (hn s))
    (hi.indicator measurableSet_ball) (.of_forall fun s => ?_)
  by_cases h : s ∈ ball c δ
  · rw [indicator_of_mem h]
    exact mul_le_of_le_one_left (hn _) (hα.2.2 _).2
  simp only [indicator_of_notMem h,le_refl,image_eq_zero_of_notMem_tsupport (fun he => h (hs he)),zero_mul]

theorem TemporalTests.visible (h : TemporalTests σ time freq Q)
    (ht : Continuous time) (hf : Continuous freq) (z : X) (hz : z ∈ σ.support) :
    Visible Q (time z) (freq z) := by
  intro ψ hψ h₁ δ hδ
  obtain ⟨α,hα,h₂,hs⟩ := point_weight (freq z) hδ
  obtain ⟨hi,K,hK,hh⟩ := h ψ hψ α hα
  let f := fun y => ψ (time y)^2 * α (freq y)
  have hc : Continuous f :=
    ((hψ.1.continuous.comp ht).pow 2).mul (hα.1.continuous.comp hf)
  have hn : 0 ≤ f := fun y => mul_nonneg (sq_nonneg _) (hα.2.2 _).1
  have hp : 0 < f z := by simp [f,h₁,h₂]
  have hm : 0 < ∫ y, f y ∂σ :=
    (integral_pos_iff_support_of_nonneg hn hi).mpr
      ((Measure.mem_support_iff_forall z).mp hz _
        (hc.continuousAt.eventually (lt_mem_nhds hp) |>.mono fun _ he => he.ne'))
  refine ⟨((∫ y, f y ∂σ)/2)/K,by positivity,?_⟩
  filter_upwards [hh _ (half_pos hm)] with j hj
  obtain ⟨hi',hn',hu⟩ := hj
  rw [div_le_iff₀' hK]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (interval_le hi' hn' hα hs) hK.le)
  change (∫ y, f y ∂σ) ≤ K * (∫ s, α s * Q j ψ s) + (∫ y, f y ∂σ)/2 at hu
  linarith only [hu]

end Stacks.Micro
