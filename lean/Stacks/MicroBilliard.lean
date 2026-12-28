-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.MicroRay

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Packets Stacks.Billiard Metric
open scoped ContDiff RealInnerProductSpace FourierTransform
namespace Stacks.Micro
variable {d : ℕ} {E : Set (Euc d)} {r : ℝ}

theorem WithRays.paths {Γ : Travel d} (h : WithRays E Γ) (ho : IsOpen E) : UnitPaths E Γ := by
  refine ⟨h.1,?_⟩
  intro x hx y hy v w t ht he
  obtain ⟨B,X,V,hX,h₁,h₂,h₃,h₄⟩ := h.2 x hx y hy v w t ht he
  refine ⟨X,V,hX.track ho,h₁,h₂,h₃,h₄,fun s hs => ?_⟩
  simpa only [h₁,abs_of_nonneg hs.1] using hX.speed_bound ho s

theorem Propagates.support (h : Propagates d) : SupportLaw d := by
  intro E hE
  obtain ⟨Γ,hΓ,hp⟩ := h _ hE
  have ho := hE.1.1
  refine ⟨Γ,hΓ.paths ho,?_⟩
  intro r hr μ ν hf t y p τ hz hu s hs
  obtain ⟨B,X,V,hX,h₀,hΓ'⟩ :=
    hp (r+1) (by positivity) μ ν hf t y p τ hz hu (by linarith [abs_nonneg s])
  have hw (u) (hu : u ∈ uIcc (0:ℝ) s) : ‖X u‖ < r+1 := by
    have hv := hX.speed_bound ho u
    rw [h₀,dist_eq_norm] at hv
    have he : |u| ≤ |s| := by
      rcases le_total 0 s with h|h
      · rw [uIcc_of_le h] at hu
        rw [abs_of_nonneg hu.1,abs_of_nonneg h]
        exact hu.2
      rw [uIcc_of_ge h] at hu
      simpa [abs_of_nonpos hu.2,abs_of_nonpos h] using hu.1
    linarith [norm_sub_norm_le (X u) y]
  obtain ⟨hz',he⟩ := hΓ' s hw
  refine ⟨X s,V s,hz',?_⟩
  rcases he with ⟨hl,hl'⟩|⟨hl,hl'⟩
  · exact .inl (by rwa [abs_of_nonneg hl])
  exact .inr (by rwa [abs_of_nonpos hl])

open Short

theorem propagated_models (hd : 2 ≤ d) (iv : LocalDirichlet d)
    (hp : LocalSlices d) (hm : FrozenLaw d) (h₁ : MeasureLaw d) (h₂ : Propagates d) :
    Stretch.ModelEstimates d :=
  measure_models hd iv hp hm h₁ h₂.support

end Stacks.Micro
