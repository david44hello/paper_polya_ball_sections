-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.Paley
public import Stacks.ProfileRapid
public import Drum.Proofs.Axial
public import Stacks.Ball

@[expose] public noncomputable section
open Drum MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace FourierTransform
namespace Stacks.Solid
open Stationary

variable {R : ℝ} {F : ℂ → ℂ}

/-- Boundary values on the line with transverse squared frequency b. -/
def line (F : ℂ → ℂ) (b t : ℝ) : ℂ := F ((b + (2 * π * t)^2 : ℝ) : ℂ)

theorem line_integrable (hf : Radial.Fast R F) {b : ℝ} (hb : 0 ≤ b) :
    Integrable (line F b) := by
  have hl (t : ℝ) : ‖t‖^2 ≤ b + (2 * π * t)^2 := by
    rw [Real.norm_eq_abs, sq_abs, mul_pow]
    have hp : 1 ≤ (2 * π)^2 := one_le_pow₀ (by linarith [Real.pi_gt_three])
    exact (le_mul_of_one_le_left (sq_nonneg _) hp).trans (le_add_of_nonneg_left hb)
  have h := hf.polynomial (μ := volume) (by fun_prop) hl 0
  have hc := hf.entire.continuous
  apply Integrable.mono' h (by unfold line; fun_prop)
  exact ae_of_all _ fun t => by simp [line]

/-- On the exterior ray the Paley test identity gives pointwise vanishing,
since the boundary is integrable and its transform is continuous. -/
theorem line_zero (hf : Radial.Fast R F) {b : ℝ} (hb : 0 ≤ b)
    {s : ℝ} (hs : R < s) : 𝓕 (line F b) s = 0 := by
  let P (z : ℂ) := F (b + (z * Complex.I)^2)
  have he : Differentiable ℂ P := hf.entire.comp (by fun_prop)
  have hg : ∃ C : ℝ, 0 < C ∧ ∀ z, ‖P z‖ ≤ C * (1 + ‖z‖) * Real.exp (R * |z.re|) := by
    obtain ⟨C,hC,h⟩ := hf.growth
    refine ⟨C,hC,fun z => ?_⟩
    have h' := h b hb (z * Complex.I)
    rw [Complex.mul_I_im] at h'
    exact h'.trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right hC.le (by simp)) (Real.exp_pos _).le)
  have hP (t : ℝ) : Paley.boundary P t = line F b (-t) := by
    unfold Paley.boundary P line
    congr 1
    rw [mul_assoc, Complex.I_mul_I]
    push_cast
    ring
  have hi := line_integrable hf hb
  have hc := Sobolev.continuous_transform hi
  have hz : ∀ᵐ x : ℝ, x ∈ Ioi R → 𝓕 (line F b) x = 0 := by
    apply isOpen_Ioi.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hc.locallyIntegrable.locallyIntegrableOn _)
    intro φ hd hk ht
    have hiφ : Integrable (fun x => (φ x : ℂ)) :=
      (hd.continuous.integrable_of_hasCompactSupport hk).ofReal
    simp only [Complex.real_smul]
    rw [← Sobolev.fourier_swap hiφ hi]
    refine Eq.trans ?_ (Paley.test_pair_zero he hg hd hk (.inl ht))
    rw [← integral_neg_eq_self
      (fun t => 𝓕 (fun x => (φ x : ℂ)) t * line F b t) volume]
    simp only [Real.fourierInv_eq_fourier_neg, hP]
  have hz' : 𝓕 (line F b) =ᵐ[volume.restrict (Ioi R)] fun _ => 0 :=
    (ae_restrict_iff' measurableSet_Ioi).mpr hz
  exact Measure.eqOn_open_of_ae_eq hz' isOpen_Ioi hc.continuousOn
    continuous_const.continuousOn hs

theorem line_scaled_zero (hf : Radial.Fast R F) {b : ℝ} (hb : 0 ≤ b)
    {a s : ℝ} (ha : 0 < a) (hs : R/a < s) :
    (∫ t : ℝ, Real.fourierChar (-(t*s)) • F ((b + (2*π/a*t)^2 : ℝ) : ℂ)) = 0 := by
  let g (t : ℝ) := Real.fourierChar (-(t * (s*a))) • line F b t
  have hz : (∫ t, g t) = 0 := by
    rw [← Real.fourier_real_eq]
    exact line_zero hf hb ((div_lt_iff₀ ha).mp hs)
  have h := Measure.integral_comp_smul volume g a⁻¹
  rw [hz, smul_zero] at h
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun t => ?_)) h
  unfold g line
  rw [smul_eq_mul, show a⁻¹ * t * (s*a) = t*s by field_simp,
    show 2*π*(a⁻¹*t) = 2*π/a*t by ring]

end Stacks.Solid
