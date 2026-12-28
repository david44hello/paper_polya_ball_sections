-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.Sobolev
public import Stacks.PaleyContour

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped FourierTransform ComplexConjugate ContDiff
namespace Stacks.Paley

open Sobolev

variable {P : ℂ → ℂ} {R : ℝ} {u : LineL2}

theorem boundary_continuous (ha : Differentiable ℂ P) : Continuous (boundary P) := by
  unfold boundary
  exact ha.continuous.comp (by fun_prop : Continuous (fun k : ℝ =>
    ((-2 * Real.pi * k : ℝ) : ℂ) * Complex.I))

theorem boundary_memLp (ha : Differentiable ℂ P) {s : ℕ}
    (hi : Integrable (fun k : ℝ => (1+|k|)^s * ‖boundary P k‖^2)) :
    MemLp (boundary P) 2 volume := by
  have hc := boundary_continuous ha
  rw [memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable]
  refine hi.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards with k
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (by simp))

theorem inverse_test (hu : ⇑u =ᵐ[volume] boundary P)
    {φ : ℝ → ℝ} (hc : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    (∫ x, φ x • (𝓕⁻ u : LineL2) x) =
      ∫ k, 𝓕⁻ (fun x => (φ x : ℂ)) k * boundary P k := by
  simp only [Complex.real_smul]
  change (∫ x, test hc hk x * (𝓕⁻ u : LineL2) x) = _
  rw [inverse_pair]
  refine integral_congr_ae ?_
  filter_upwards [hu] with k he
  rw [he]
  rfl

/-- On each exterior ray, every test pairs to zero with the L² inverse. -/
theorem inverse_supported (ha : Differentiable ℂ P)
    (hg : ∃ C : ℝ, 0 < C ∧ ∀ z, ‖P z‖ ≤ C * (1 + ‖z‖) * Real.exp (R * |z.re|))
    (hu : ⇑u =ᵐ[volume] boundary P) :
    ∀ᵐ x, x ∉ Icc (-R) R → (𝓕⁻ u : LineL2) x = 0 := by
  have hloc := (Lp.memLp (𝓕⁻ u : LineL2)).locallyIntegrable (by norm_num)
  have hz (U : Set ℝ) (ho : IsOpen U) (h : U = Ioi R ∨ U = Iio (-R)) :
      ∀ᵐ x, x ∈ U → (𝓕⁻ u : LineL2) x = 0 := by
    apply ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hloc.locallyIntegrableOn U)
    intro φ hc hk ht
    rw [inverse_test hu hc hk]
    apply test_pair_zero ha hg hc hk
    rcases h with rfl | rfl
    · exact .inl ht
    · exact .inr ht
  filter_upwards [hz _ isOpen_Ioi (.inl rfl), hz _ isOpen_Iio (.inr rfl)] with x hx hy
  intro h
  exact (lt_or_ge x (-R)).elim hy fun hl => hx (lt_of_not_ge fun hr => h ⟨hl, hr⟩)

theorem test_symmetry (φ : ℝ → ℝ) (k : ℝ) :
    𝓕⁻ (fun x => (φ x : ℂ)) (-k) = conj (𝓕⁻ (fun x => (φ x : ℂ)) k) := by
  simp only [Real.fourierInv_eq_fourier_neg, ← boundary_profile, boundary,
    Stationary.laplaceProfile, ← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp [← Complex.exp_conj, map_ofNat]

/-- Hermitian symmetry makes the inverse real by testing its imaginary part. -/
theorem inverse_real (hs : ∀ k : ℝ, boundary P (-k) = conj (boundary P k))
    (hu : ⇑u =ᵐ[volume] boundary P) :
    ∀ᵐ x, ((𝓕⁻ u : LineL2) x).im = 0 := by
  let v : LineL2 := 𝓕⁻ u
  apply ae_eq_zero_of_integral_contDiff_smul_eq_zero
    ((Lp.memLp v).im.locallyIntegrable (by norm_num))
  intro φ hc hk
  have hint : Integrable (fun x => φ x • v x) :=
    ((Lp.memLp v).locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
      hc.continuous hk
  have he : conj (∫ x, φ x • v x) = ∫ x, φ x • v x := by
    let G (k : ℝ) := 𝓕⁻ (fun x => (φ x : ℂ)) k * boundary P k
    have e : (∫ x, φ x • v x) = ∫ k, G k := inverse_test hu hc hk
    rw [e, ← integral_conj]
    refine Eq.trans ?_ (integral_neg_eq_self G volume)
    refine integral_congr_ae (ae_of_all _ fun k => ?_)
    simp only [G, test_symmetry, hs, map_mul]
  have e := (integral_im hint).trans (Complex.conj_eq_iff_im.mp he)
  simpa [v, Complex.real_smul] using e

end Stacks.Paley
