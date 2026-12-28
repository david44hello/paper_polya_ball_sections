-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.EvenArc
public import Stacks.EvenCutoff
public import Stacks.EvenPrincipalValue

@[expose] public section

noncomputable section

namespace Stacks.Even

open MeasureTheory Set Filter Polynomial
open scoped Topology Real ContDiff

/-! ### Vanishing in even transverse dimensions

The final theorem starts from the spectral stationary equation, compact support
and a weak derivative in L⁴. The first two results also allow a prescribed L⁴
limit. All statements about the original functions hold almost everywhere. -/

variable {R : ℝ} {n : ℕ} {f b h : ℝ → ℝ}

/-- Starting with the weak equation, the only Hilbert-transform hypothesis here is
convergence of the displayed odd-kernel regularisations in L⁴ on the interval. -/
theorem vanish_of_interior_equation (hR : 0 < R) (hs : Supported R f)
    (hg : LocallyIntegrable (conjugateInput f)) (hb : MemLp b 4 volume)
    (hd : WeakDerivative n (conjugateInput f) b)
    (hh : LocallyIntegrable h) (he : InteriorEquation R n h)
    (ht : Tendsto (fun ε => eLpNorm (regularized R b ε - h) 4
      (volume.restrict (Ioo (-R) R))) (𝓝[>] 0) (𝓝 0)) :
    (∀ᵐ x ∂volume.restrict (Ioo (-R) R), h x = 0) ∧
      (∀ᵐ x, b x = 0) ∧ (∀ᵐ x, conjugateInput f x = 0) ∧ ∀ᵐ x, f x = 0 := by
  obtain ⟨c, p, hp, heq⟩ := he.representative hR hh
  have hm := (moment_identity_of_L4 hR (hb.restrict _) ht).congr heq
  obtain ⟨hp0, hb0, hg0⟩ := vanish_of_weak_derivative hR hp hg
    (hb.locallyIntegrable (by norm_num)) hs.conjugateInput hd hm
  refine ⟨?_, hb0, hg0, ae_zero_of_conjugateInput hg0⟩
  filter_upwards [heq, ae_restrict_mem measurableSet_Ioo] with x hx hx'
  exact hx.trans (hp0 x hx')

/-- The stationary equation in the principal value representation forces the
original input to vanish. This includes n = 0. -/
theorem vanish_of_stationary (hR : 0 < R) (hs : Supported R f)
    (hg : LocallyIntegrable (conjugateInput f)) (hb : MemLp b 4 volume)
    (hd : WeakDerivative n (conjugateInput f) b)
    (hh : LocallyIntegrable h)
    (ht : Tendsto (fun ε => eLpNorm (regularized R b ε - h) 4
      (volume.restrict (Ioo (-R) R))) (𝓝[>] 0) (𝓝 0))
    (he : Stationary R n f) : ∀ᵐ x, f x = 0 :=
  (vanish_of_interior_equation hR hs hg hb hd hh
    (he.interior hd hs (hb.locallyIntegrable (by norm_num)) ht) ht).2.2.2

/-- Both frequency integrals in the stationarity hypothesis are genuine
Lebesgue integrals. In particular the cosine transform is taken first. -/
theorem spectrum_integrable {φ : ℝ → ℝ} (hφ : Test R φ) (n : ℕ) :
    IntegrableOn (fun k => k * (1 + k ^ 2) ^ n * action (cosine k) φ) (Ioi 0) ∧
    IntegrableOn (fun t => t * (1 - t ^ 2) ^ n * action (decay t) φ) (Ioc 0 1) := by
  have ht := hφ.kernelOp_test n
  constructor
  · have hi := (sine_action_integrable ht).integrableOn (s := Ioi 0)
    apply (hi.const_mul ((-1 : ℝ) ^ (n + 1))).congr
    refine .of_forall fun k => ?_
    simp only [sine_kernelOp hφ, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow]
  · have hi : IntegrableOn (fun t => action (decay t) (kernelOp n φ)) (Ioc 0 1) :=
      (low_prod_integrable ht).integral_prod_right
    apply (hi.const_mul ((-1 : ℝ) ^ n)).congr
    refine .of_forall fun t => ?_
    simp only [decay_kernelOp hφ, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow]

/-- From spectral stationarity to vanishing. All Hilbert-transform estimates
needed here are proved on tests. The only Sobolev input required of f is
local integrability and existence of the indicated L⁴ weak derivative of
its exponentially weighted reflection. -/
theorem vanish_of_spectral_stationary (hR : 0 < R) (hs : Supported R f)
    (hf : LocallyIntegrable f) (hb : MemLp b 4 volume)
    (hd : WeakDerivative n (conjugateInput f) b)
    (he : SpectralStationary R n f) : ∀ᵐ x, f x = 0 := by
  have hb' := hb.locallyIntegrable (by norm_num)
  have hg := locallyIntegrable_conjugateInput (hs.integrable hf)
  have hsb := hd.supported hs.conjugateInput hb'
  obtain ⟨c, p, hp, hh⟩ := (he.stationary hf hs).hilbert_profile hR hs hb' hd
  have hm := moment_identity_of_tests hR hsb hb hh
  obtain ⟨_, _, hg0⟩ := vanish_of_weak_derivative hR hp hg hb' hs.conjugateInput hd hm
  exact ae_zero_of_conjugateInput hg0

end Stacks.Even
end
