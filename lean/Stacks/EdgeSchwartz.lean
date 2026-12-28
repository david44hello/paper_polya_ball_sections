-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.EdgeMoment

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open scoped FourierTransform ContDiff

namespace Stacks.Edges

theorem Test.schwartz {f : ℝ → ℝ} {R : ℝ} (hf : Test f R) (hr : Rapid f) :
    ∃ g : SchwartzMap ℝ ℂ, ∀ x, g x = f x := by
  let F := fun x => (f x : ℂ)
  have hc : ContDiff ℝ ∞ (𝓕 F) := by
    apply Real.contDiff_fourier (N := ⊤)
    intro n _
    simpa only [F,Real.norm_eq_abs,Complex.norm_real,abs_mul,abs_pow,abs_abs] using (hr n).abs
  have hk : HasCompactSupport (𝓕 F) := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R))
    intro x hx
    exact abs_le.mp (le_of_not_gt fun h => hx (hf.limited x h))
  have h : Continuous F := Complex.continuous_ofReal.comp hf.cont
  have hi : Integrable F := hf.integrable.ofReal
  have he := h.fourierInv_fourier_eq hi (hc.continuous.integrable_of_hasCompactSupport hk)
  refine ⟨𝓕⁻ (hk.toSchwartzMap hc),fun x => ?_⟩
  rw [SchwartzMap.fourierInv_coe]
  exact congrFun he x

theorem Test.decay {f : ℝ → ℝ} {R : ℝ} (hf : Test f R) (hr : Rapid f) (n : ℕ) :
    ∃ C : ℝ, ∀ s : ℝ, (1+|s|)^n * |f s| ≤ C := by
  obtain ⟨g,hg⟩ := hf.schwartz hr
  have h (s : ℝ) := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ)
    (m := (n,0)) (k := n) (n := 0) le_rfl le_rfl g s
  simp only [norm_iteratedFDeriv_zero,hg,Complex.norm_real,Real.norm_eq_abs] at h
  exact ⟨_,h⟩

end Stacks.Edges
