-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.Transfer
public import Drum.Proofs.AxialFourier

@[expose] public noncomputable section
open MeasureTheory Set Drum Drum.Axial Real
open scoped ENNReal RealInnerProductSpace FourierTransform
namespace Stacks.Moment

theorem power_integral (B : Domain) (g : Euc B.dim → ℝ) :
    (∫ ξ, g ξ ∂power B) = ∫ ξ, g ξ * ‖ceP B.carrier ξ‖ ^ 2 := by
  have hi : Integrable (B.carrier.indicator (fun _ => (1:ℂ))) :=
    (integrableOn_const B.good.2.2.ne).integrable_indicator B.good.1.measurableSet
  have h2 := memLp_indicator_const 2 B.good.1.measurableSet.nullMeasurableSet
    (1:ℂ) (Or.inr B.good.2.2.ne)
  have hae : (transform B : Euc B.dim → ℂ) =ᵐ[volume] ceP B.carrier :=
    lp_fourier_ae hi h2
  have heq : power B = volume.withDensity
      (fun ξ => ENNReal.ofReal (‖ceP B.carrier ξ‖ ^ 2)) := by
    apply withDensity_congr_ae
    filter_upwards [hae] with ξ hξ
    rw [hξ]
  have hc : Continuous (ceP B.carrier) :=
    VectorFourier.fourierIntegral_continuous (L := innerₗ (Euc B.dim)) Real.continuous_fourierChar
      continuous_inner hi
  have hm : Measurable (fun x => ‖ceP B.carrier x‖^2) := (hc.norm.pow 2).measurable
  rw [heq, integral_withDensity_eq_integral_toReal_smul
    hm.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul, mul_comm]

theorem coordinate_length {q : ℕ} (i : Fin q) (ξ : Euc q) :
    √(perpendicular i ξ) = ceR (EuclideanSpace.single i 1) ξ := by
  have he : ⟪ξ,EuclideanSpace.single i (1:ℝ)⟫ = ξ i :=
    (EuclideanSpace.inner_single_right i (1:ℝ) ξ).trans (by simp)
  rw [ceR, he]
  have hv : perpendicular i ξ = (2*π)^2 * (‖ξ‖^2 - ξ i ^2) := by
    rw [perpendicular,radial,component,norm_smul,Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < 2*π)]
    ring
  rw [hv,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)]

/-- Express the measured transverse frequency in the angle convention of
the finite phase argument. -/
theorem coordinate_weight {q : ℕ} (hq : 2 ≤ q) (t : ℝ) (_ht : 0 < t)
    (i : Fin q) (ξ : Euc q) :
    weight hq t (perpendicular i ξ) =
      sharpWeight q (ceR (EuclideanSpace.single i 1) ξ / √t) := by
  rw [weight, representative, coordinate_length, sharpWeight,
    dite_eq_left (by omega : 0 < q-1)]
  apply congrArg (fun z => Chord.W z / Chord.J (q-1))
  ext j
  by_cases h : j = ⟨0, by omega⟩
  · subst j
    simp [inv_mul_eq_div]
  · simp [h]

/-- Coordinate-axis specialization of the closed, all-direction estimate. -/
theorem weighted_of_sharp (phase : SharpCount) : Weighted := by
  intro B hq t ht i
  have he : ‖(EuclideanSpace.single i 1 : Euc B.dim)‖ = 1 := by simp
  have hh := (phase _ hq B.carrier B.good.1 B.good.2.2 _ he t ht).2.2
  have hw := weylConst_pos (le_refl (0:ℝ)) B.dim
  have hp := mul_pos hw (Real.rpow_pos_of_pos ht ((B.dim:ℝ)/2))
  rw [power_integral]
  simp_rw [coordinate_weight hq t ht]
  rw [Domain.deficit, Real.sq_sqrt ht.le, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast ht.le,
    show (1:ℝ)/2 * B.dim = (B.dim:ℝ)/2 by ring, neg_sub, sub_le_iff_le_add,
    div_le_iff₀ hp]
  unfold countGap at hh
  unfold Domain.size
  rw [Real.sqrt_eq_rpow] at hh
  linarith only [hh]

end Stacks.Moment
