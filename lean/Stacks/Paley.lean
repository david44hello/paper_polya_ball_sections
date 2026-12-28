-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.Sobolev
public import Stacks.PaleySupport

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped FourierTransform ComplexConjugate
namespace Stacks.Paley

/-- The imaginary-axis values determine the entire function. -/
theorem boundary_ext {P Q : ℂ → ℂ} (ha : Differentiable ℂ P) (hb : Differentiable ℂ Q)
    (he : boundary P = boundary Q) : P = Q := by
  let L (k : ℝ) : ℂ := ((-2 * Real.pi * k : ℝ) : ℂ) * Complex.I
  have hc : Continuous L := by unfold L; fun_prop
  have ht : Tendsto L (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h0 : L 0 = 0 := by simp [L]
      exact h0 ▸ (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with k hk
      have hk' : 0 < k := hk
      change L k ≠ 0
      simp [L, hk'.ne', Real.pi_ne_zero]
  exact (ha.differentiableOn.analyticOnNhd isOpen_univ).eq_of_frequently_eq
    (hb.differentiableOn.analyticOnNhd isOpen_univ)
    (ht.frequently (Eventually.of_forall fun k => congrFun he k).frequently)

/-- Choose a pointwise compactly supported real representative of the inverse
and identify its classical Fourier transform everywhere by continuity. -/
theorem reconstruct {P : ℂ → ℂ} {R : ℝ} {u : Sobolev.LineL2}
    (ha : Differentiable ℂ P) (hu : ⇑u =ᵐ[volume] boundary P)
    (hs : ∀ᵐ x, x ∉ Icc (-R) R → (𝓕⁻ u : Sobolev.LineL2) x = 0)
    (hr : ∀ᵐ x, ((𝓕⁻ u : Sobolev.LineL2) x).im = 0) :
    ∃ f : ℝ → ℝ, HasCompactSupport f ∧ Integrable f ∧ Even.Supported R f ∧ MemLp f 2 volume ∧
      Sobolev.spectrum f = boundary P := by
  let v : Sobolev.LineL2 := 𝓕⁻ u
  let f : ℝ → ℝ := (Icc (-R) R).indicator (fun x => (v x).re)
  have outside (x : ℝ) (hx : x ∉ Icc (-R) R) : f x = 0 := indicator_of_notMem hx _
  have hk : HasCompactSupport f := HasCompactSupport.intro isCompact_Icc outside
  have hf : Even.Supported R f := ae_of_all _ outside
  have h₂ : MemLp f 2 volume := (Lp.memLp v).re.indicator measurableSet_Icc.nullMeasurableSet
  have hi := hf.integrable (h₂.locallyIntegrable (by norm_num))
  have hv : ⇑v =ᵐ[volume] fun x => (f x : ℂ) := by
    filter_upwards [hs, hr] with x hx hy
    by_cases hm : x ∈ Icc (-R) R
    · unfold f
      rw [indicator_of_mem hm]
      exact Complex.ext rfl (by simpa only [Complex.ofReal_im] using hy)
    · rw [outside x hm, Complex.ofReal_zero]
      exact hx hm
  have he := Sobolev.fourier_coe hi.ofReal hv
  rw [show (𝓕 v : Sobolev.LineL2) = u from FourierTransform.fourier_fourierInv_eq u] at he
  exact ⟨f, hk, hi, hf, h₂, Measure.eq_of_ae_eq (he.symm.trans hu)
    (Sobolev.spectrum_continuous hi) (boundary_continuous ha)⟩

/-- The forward one-dimensional Paley–Wiener passage in Lemma 2.1. -/
theorem forward {P : ℂ → ℂ} {R : ℝ} (hr : 0 < R) (s : ℕ)
    (ha : Differentiable ℂ P)
    (hg : ∃ C : ℝ, 0 < C ∧ ∀ z, ‖P z‖ ≤ C * (1 + ‖z‖) * Real.exp (R * |z.re|))
    (hs : ∀ k : ℝ, boundary P (-k) = conj (boundary P k))
    (hi : Integrable (fun k : ℝ => (1+|k|)^s * ‖boundary P k‖^2)) :
    ∃ f : ℝ → ℝ, HasCompactSupport f ∧ Integrable f ∧ Even.Supported R f ∧ MemLp f 2 volume ∧
      Sobolev.Weight s f ∧ ∀ z : ℂ, P z = Stationary.laplaceProfile f z := by
  -- The two ray arguments actually work without positivity of the radius.
  have _ := hr
  have h₂ := boundary_memLp ha hi
  let u : Sobolev.LineL2 := h₂.toLp _
  have hu : ⇑u =ᵐ[volume] boundary P := h₂.coeFn_toLp
  obtain ⟨f, hk, hf, hsup, hm, he⟩ :=
    reconstruct ha hu (inverse_supported ha hg hu) (inverse_real hs hu)
  refine ⟨f, hk, hf, hsup, hm, ?_, ?_⟩
  · unfold Sobolev.Weight
    rw [he]
    exact hi
  · have hline : boundary P = boundary (Stationary.laplaceProfile f) := by
      rw [boundary_profile]
      exact he.symm
    exact congrFun (boundary_ext ha (entire hk hf) hline)

end Stacks.Paley
