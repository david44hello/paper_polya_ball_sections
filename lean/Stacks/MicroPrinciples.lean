-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.MicroFlux
public import Stacks.MicroMetric

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Packets Stacks.Billiard Metric
open scoped ContDiff RealInnerProductSpace FourierTransform
namespace Stacks.Micro
variable {d : ℕ} {E : Set (Euc d)} {r : ℝ}

open Stacks.Short
/-- X¹ regularity on the fixed chart and Y¹ convergence of the metric
coefficients, here with constant density factor one. -/
structure ApproachesFlat (F : MovingFrame d) : Prop where
  smooth : ∀ j v w, ContDiff ℝ ∞ (metric (F.e j) v w)
  positive : ∀ j x v, v ≠ 0 → 0 < metric (F.e j) v v x
  limit : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ x v w : Euc d,
      |metric (F.e j) v w x - ⟪v,w⟫| ≤ ε * ‖v‖ * ‖w‖ ∧
      ‖fderiv ℝ (metric (F.e j) v w) x‖ ≤ ε * ‖v‖ * ‖w‖

theorem MovingFrame.flat (F : MovingFrame d) : ApproachesFlat F := by
  refine ⟨fun j => metric_smooth (F.smooth j).1,?_,
    metric_limit _ (fun j => (F.smooth j).1) F.forward⟩
  intro j x v hv
  have hf := ((F.smooth j).1.differentiable (by simp) x).hasFDerivAt
  have hg := ((F.smooth j).2.differentiable (by simp) (F.e j x)).hasFDerivAt
  have he := hg.comp x hf
  rw [show (F.e j).symm ∘ (F.e j) = id from funext (F.e j).symm_apply_apply] at he
  have hi : (fderiv ℝ (F.e j) x) v ≠ 0 := by
    intro hn
    have hl := DFunLike.congr_fun he.fderiv v
    rw [fderiv_id,ContinuousLinearMap.comp_apply,hn,map_zero] at hl
    exact hv hl
  rw [metric,real_inner_self_eq_norm_sq]
  exact sq_pos_of_pos (norm_pos_iff.mpr hi)

/-- The finite-band measure input on one compact manifold. Temporal
frequency is retained in the transport equation. -/
def MeasureLaw (d : ℕ) :=
  ∀ E : Set (Euc d), Stretch.Smooth E →
    ∀ (r : ℝ), 0 < r → ∀ F : MovingFrame d, ApproachesFlat F →
    ∀ R : ℕ → ℝ, Tendsto R atTop atTop → ∀ g : ℕ → ℝ → Euc d → ℂ,
    (∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ j in atTop, Forced (F.e j '' E) (r+2) (2*π*R j) M (g j)) →
    ∃ (ψ : ℕ → ℕ) (μ : Measure (Phase d)) (ν : Measure (Impact d)), StrictMono ψ ∧
      Measured (pull F g ∘ ψ) (R ∘ ψ) (μ.map Prod.fst) ∧ Flux E (r+1) μ ν

/-- On the unit spatial shell, rescaling the Hamilton parameter by two
gives temporal speed minus tau. -/
def SupportLaw (d : ℕ) :=
  ∀ E : Set (Euc d), Stretch.Smooth E → ∃ Γ : Travel d, UnitPaths E Γ ∧
    ∀ r : ℝ, 0 < r → ∀ (μ : Measure (Phase d)) (ν : Measure (Impact d)),
      Flux E (r+1) μ ν → ∀ (t : ℝ) (y p : Euc d) (τ : ℝ),
        ((t,y,p),τ) ∈ μ.support → ‖p‖ = 1 → ∀ s : ℝ, ‖y‖ + |s| < r+1 →
        ∃ x u : Euc d, ((t-τ*s,x,u),τ) ∈ μ.support ∧
          ((y,x,p,u,|s|) ∈ Γ ∨ (x,y,u,p,|s|) ∈ Γ)

theorem from_laws (hm : MeasureLaw d) (hs : SupportLaw d) : CompactWaves d := by
  intro E hE
  obtain ⟨Γ,hΓ,hh⟩ := hs E hE
  refine ⟨Γ,hΓ,?_⟩
  intro r hr F R hR g hg
  obtain ⟨ψ,μ,ν,hψ,ht,hf⟩ := hm E hE r hr F F.flat R hR g hg
  have he := ht.detects (hR.comp hψ.tendsto_atTop)
  rw [hf.image] at he
  refine ⟨ψ,_,hψ,he,?_⟩
  rintro t y p hy ⟨⟨_,τ⟩,hz,rfl⟩ hp
  have hτ : |τ| = 1 := (hf.characteristic _ hz).2.1.symm.trans hp
  have hu : τ ≠ 0 := abs_pos.mp (zero_lt_one.trans_eq hτ.symm)
  have ht' : |t/τ| = |t| := by rw [abs_div,hτ,div_one]
  obtain ⟨x,u,hx,hR'⟩ := hh r hr μ ν hf t y p τ hz hp (t/τ) (by rw [ht'];linarith)
  rw [mul_div_cancel₀ _ hu,sub_self] at hx
  rw [ht'] at hR'
  exact ⟨x,u,⟨((0,x,u),τ),hx,rfl⟩,hR'.symm⟩

theorem measure_models (hd : 2 ≤ d) (iv : LocalDirichlet d)
    (hp : LocalSlices d) (hm : FrozenLaw d) (h₁ : MeasureLaw d) (h₂ : SupportLaw d) :
    Stretch.ModelEstimates d :=
  compact_models hd iv hp hm (from_laws h₁ h₂)

end Stacks.Micro
