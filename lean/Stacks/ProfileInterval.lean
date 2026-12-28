-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Stacks.ProfileCore
public import Stacks.ProfileData
public import Stacks.Paley
public import Stacks.ProfileRapid
@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal ComplexConjugate FourierTransform
namespace Stacks.Radial
open Stationary
variable {R : ℝ} {s m : ℕ} {F G : ℂ → ℂ}


/-- Lemma 2.1. On the imaginary axis the square of the modulus acquires
the exact weight s = m-1. Support, reality and inversion use the
one-dimensional Paley–Wiener argument in Paley.forward. -/
theorem interval (hr : 0 < R) (h : Data R s F G) :
    ∃ f : ℝ → ℝ, HasCompactSupport f ∧ Integrable f ∧ Even.Supported R f ∧ MemLp f 2 volume ∧
      Sobolev.Weight s f ∧ ∀ z, combinedProfile F G z = laplaceProfile f z :=
  Paley.forward hr s (differentiable_combinedProfile h.entireF h.entireG)
    (growth hr h) (hermitian h) (weighted_boundary h)

/-- A stationary pair of profiles with the radial Fourier data is zero. -/
theorem rigidity (hr : 0 < R) (hm : 1 ≤ m) (h : Data R (m-1) F G)
    (ht : ∀ η, Even.Test R η → Integrable (Ball.integrand m F G η) ∧
      spectralVariation m F G (variationF η) (variationG η) = 0) :
    (∀ z, F z = 0) ∧ (∀ z, G z = 0) := by
  obtain ⟨f,hk,hi,hs,h2,hw,hP⟩ := interval hr h
  have hreg := Sobolev.regular hm hr hs hi h2 hw
  have he (η) (hη : Even.Test R η) :
      kernelPairing ((m:ℝ)/2-1) (lineConv f η) = 0 := by
    obtain ⟨hint,heq⟩ := ht η hη
    exact kernelPairing_lineConv_eq_zero_of_spectralVariation_eq_zero hm h.realF h.realG hP
      hk hi hη.compact hη.1.continuous hint heq
  have hz := Ball.vanish hm hr hs hi hreg he
  apply profiles_eq_zero_of_combinedProfile_eq_zero h.entireF.continuous.continuousAt
  intro z
  rw [hP,laplaceProfile]
  apply integral_eq_zero_of_ae
  filter_upwards [hz] with x hx
  simp [hx]

end Stacks.Radial
