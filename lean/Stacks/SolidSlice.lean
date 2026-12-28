-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.Paley
public import Stacks.ProfileRapid
public import Drum.Proofs.Axial
public import Stacks.Ball
public import Stacks.SolidLine
public import Stacks.SolidDecay

@[expose] public noncomputable section
open Drum MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace FourierTransform
namespace Stacks.Solid
open Stationary

variable {n : ℕ} {a R : ℝ} {F : ℂ → ℂ}

/-- The transverse space is allowed to have dimension zero. Reflect the
axial vector of length ‖w‖ directly onto w, as in Axial.direction. -/
theorem align (hn : 1 ≤ n) (w : Euc n) :
    ∃ A : Axial.Direction n, Axial.coords A (‖w‖, 0) = w := by
  have hdim : Module.finrank ℝ (Axial.Split n) = n := by
    rw [(WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (Axial.Plane n)).toLinearEquiv.finrank_eq,
      Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]
    omega
  let A : Axial.Direction n :=
    ((stdOrthonormalBasis ℝ (Axial.Split n)).reindex (finCongr hdim)).repr
  let z := Axial.coords A (‖w‖, 0)
  have hz : ‖z‖ = ‖w‖ := by
    have hh : ‖z‖^2 = ‖w‖^2 := by simp [z, Axial.coords_norm]
    nlinarith [norm_nonneg z, norm_nonneg w]
  exact ⟨A.trans (ℝ ∙ (z-w))ᗮ.reflection, Submodule.reflection_sub hz⟩

theorem phase (a : ℝ) (c u x ξ : Euc n) (F : ℂ → ℂ) :
    Real.fourierChar (-⟪ξ,x⟫) • wave a c u 0 F ξ =
      Real.fourierChar (-⟪ξ,x+c⟫) • F ((‖(2*π/a) • ξ‖^2 : ℝ) : ℂ) := by
  simp only [wave, pow_zero, mul_one, Circle.smul_def, smul_eq_mul,
    Real.fourierChar_apply, inner_add_right, real_inner_comm c ξ]
  rw [← mul_assoc, ← Complex.exp_add]
  push_cast
  ring_nf

/-- For the radial factor each line in the axial decomposition gives
the same exterior point in the one-dimensional support theorem. -/
theorem radial_zero (hn : 1 ≤ n) (ha : 0 < a) (hf : Radial.Fast R F)
    (c u x : Euc n) (hx : R/a < ‖x+c‖) : 𝓕 (wave a c u 0 F) x = 0 := by
  obtain ⟨A,hA⟩ := align hn (x+c)
  let g (ξ : Euc n) := Real.fourierChar (-⟪ξ,x⟫) • wave a c u 0 F ξ
  have hi : Integrable g :=
    (Real.fourierIntegral_convergent_iff x).mpr (wave_integrable ha hf c u 0)
  have hp : Integrable (fun p => g (Axial.coords A p)) (volume.prod volume) :=
    ((Axial.coords_mp A).integrable_comp_emb
      (Axial.coords A).toHomeomorph.measurableEmbedding).mpr hi
  change (∫ ξ, g ξ) = 0
  rw [← (Axial.coords_mp A).integral_comp
    (Axial.coords A).toHomeomorph.measurableEmbedding g, integral_prod_symm _ hp]
  apply integral_eq_zero_of_ae
  refine ae_of_all _ fun z => ?_
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun t => ?_))
    (line_scaled_zero hf (sq_nonneg ((2*π/a)*‖z‖)) ha hx)
  have he : ⟪Axial.coords A (t,z), x+c⟫ = t*‖x+c‖ := by
    simpa only [hA, inner_zero_right, add_zero] using
      Axial.coords_inner A t ‖x+c‖ z 0
  dsimp only [g]
  rw [phase, he, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, Axial.coords_norm]
  ring_nf

end Stacks.Solid
