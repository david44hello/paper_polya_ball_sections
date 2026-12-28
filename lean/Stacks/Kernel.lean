-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.StationaryRepresentation
public import Stacks.Even
public import Stacks.Odd

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
namespace Stacks.Ball
open Stationary

/-- The weak kernel pairing in Section 2 is the spectral functional of
Section 3 in even dimension. Move the low-frequency integration across a
compactly supported test. -/
theorem kernel_even {R : ℝ} {φ : ℝ → ℝ} (hφ : Even.Test R φ) (n : ℕ) :
    kernelPairing n φ = Even.spectrum n φ := by
  have hh (k : ℝ) : cosineTransform φ k = Even.action (Even.cosine k) φ := by
    unfold cosineTransform Even.action Even.cosine
    simp_rw [mul_comm (Real.cos _)]
  unfold kernelPairing Even.spectrum
  simp only [Real.rpow_natCast, hh]
  congr 1
  let f := fun t u : ℝ => t * (1-t^2)^n * Real.exp (-t*u) * φ u
  have hc : Continuous (Function.uncurry f) := by
    dsimp [Function.uncurry,f]
    have := hφ.1.continuous
    fun_prop
  have hi : Integrable (Function.uncurry f) ((volume.restrict (Ioc (0:ℝ) 1)).prod volume) := by
    have hi' := hc.continuousOn.integrableOn_compact
      ((isCompact_Icc (a := (0:ℝ)) (b := 1)).prod (show IsCompact (tsupport φ) from hφ.compact))
      (μ := (volume : Measure ℝ).prod volume)
    have hprod : (volume.restrict (Ioc (0:ℝ) 1)).prod (volume : Measure ℝ) =
        (volume.prod volume).restrict (Ioc (0:ℝ) 1 ×ˢ (univ : Set ℝ)) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    rw [hprod]
    have ht : IntegrableOn (Function.uncurry f)
        ((Ioc (0:ℝ) 1 ×ˢ (univ : Set ℝ)) ∩ (Icc 0 1 ×ˢ tsupport φ))
        (volume.prod volume) := hi'.mono_set inter_subset_right
    rw [IntegrableOn] at ht
    have ha : IntegrableOn (Function.uncurry f) (Icc 0 1 ×ˢ tsupport φ)
        ((volume.prod volume).restrict (Ioc (0:ℝ) 1 ×ˢ (univ : Set ℝ))) := by
      rw [IntegrableOn, Measure.restrict_restrict
        (measurableSet_Icc.prod (isClosed_tsupport φ).measurableSet), inter_comm]
      exact ht
    rw [← integrable_indicator_iff (measurableSet_Icc.prod (isClosed_tsupport φ).measurableSet)] at ha
    refine ha.congr ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)] with z hz
    by_cases h : z.2 ∈ tsupport φ
    · exact Set.indicator_of_mem (show z ∈ Icc 0 1 ×ˢ tsupport φ from ⟨Ioc_subset_Icc_self hz.1,h⟩) _
    · have hz0 : φ z.2 = 0 := by
        by_contra hn
        exact h (subset_tsupport φ hn)
      simp [Function.uncurry, f, hz0, Set.indicator, h]
  have hlow (u : ℝ) : kernelLow n u * φ u = ∫ t in Ioc (0:ℝ) 1, f t u := by
    unfold kernelLow f
    rw [← integral_Ioc_eq_integral_Ioo, integral_mul_const]
    simp only [Real.rpow_natCast]
  simp_rw [hlow]
  rw [← integral_integral_swap hi]
  apply integral_congr_ae
  filter_upwards [] with t
  unfold f Even.action Even.decay
  simp_rw [mul_assoc (t * (1-t^2)^n), mul_comm (Real.exp _), integral_const_mul]

/-- Every smooth interior test in the stationary identity is enough
for the even-dimensional rigidity result. -/
theorem even_rigidity {R : ℝ} (hR : 0 < R) {n : ℕ} {f b : ℝ → ℝ}
    (hf : Integrable f) (hs : Even.Supported R f) (hb : MemLp b 4 volume)
    (hd : Even.WeakDerivative n (Even.conjugateInput f) b)
    (hk : ∀ η, Even.Test R η → kernelPairing n (lineConv f η) = 0) :
    ∀ᵐ x, f x = 0 := by
  apply Even.vanish_of_spectral_stationary hR hs hf.locallyIntegrable hb hd
  intro η ht
  rw [← kernel_even (ht.convolve_test hf.locallyIntegrable hs)]
  exact hk η ht

end Stacks.Ball
