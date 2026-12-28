-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.Frequency
public import Stacks.Chord
public import Stacks.Closed

@[expose] public noncomputable section
namespace Stacks.Moment
open MeasureTheory Real Drum Scalar

/-- W is radial. A displacement of the correct length on the first axis
therefore represents any perpendicular projection. -/
def representative {q : ℕ} (hq : 2 ≤ q) (v : ℝ) : Euc (q-1) :=
  EuclideanSpace.single ⟨0,by omega⟩ (√v)

theorem representative_sq {q : ℕ} (hq : 2 ≤ q) {v : ℝ} (hv : 0 ≤ v) :
    ‖representative hq v‖ ^ 2 = v := by
  simp [representative, Real.sq_sqrt hv, sq_abs]

def weight {q : ℕ} (hq : 2 ≤ q) (t v : ℝ) :=
  Chord.W ((√t)⁻¹ • representative hq v) / Chord.J (q-1)

theorem weight_majorized {q : ℕ} (hq : 2 ≤ q) {t v : ℝ} (ht : 0 < t) (hv : 0 ≤ v) :
    weight hq t v ≤ mixed q t v := by
  have h := Chord.W_div_J_energy hq (representative hq v) ht
  rw [representative_sq hq hv] at h
  rwa [weight, mixed_eq q ht hv]

/-- The coordinate-axis instances of Lemma B3.1. The variable of integration
is the Mathlib Fourier frequency and the argument of W uses angular frequency. -/
def Weighted : Prop :=
  ∀ (B : Domain) (hq : 2 ≤ B.dim) (t : ℝ), 0 < t → ∀ i : Fin B.dim,
    -B.deficit (√t) ≤ ∫ ξ, weight hq t (perpendicular i ξ) ∂power B

theorem weighted_to_mixed (hw : Weighted) (B : Domain) (hq : 2 ≤ B.dim)
    {t : ℝ} (ht : 0 < t) (i : Fin B.dim) :
    -B.deficit (√t) ≤ ∫ ξ, mixed B.dim t (perpendicular i ξ) ∂power B := by
  apply (hw B hq t ht i).trans
  by_cases h : Integrable (fun ξ => weight hq t (perpendicular i ξ)) (power B)
  · exact integral_mono h (mixed_integrable _ (by unfold perpendicular radial component; fun_prop) _ _)
      (fun ξ => weight_majorized hq ht (perp_nn i ξ))
  rw [integral_undef h]
  exact integral_nonneg fun _ => integral_nonneg fun _ => (multiplier_bounds _ _ _).1

/-- Lemma B4.2 at the product time. The probability law and the measure
of mass 5.5192 are explicit. Only Lemma B3.1 is needed as an input. -/
theorem lemma_B4_2 (hw : Weighted) (A B : Domain) (hq : 2 ≤ B.dim)
    {t : ℝ} (ht : 0 < t) :
    -B.deficit (√t) ≤ errorAt A B.dim (isotropic A B) t := by
  rw [← mix_identity A B hq ht]
  exact projection_average B hq ht (weighted_to_mixed hw B hq ht)

/-- Lemma B4.1 at the product time. A single pair of nonnegative costs
must work simultaneously for all lengths. -/
def Gradient : Prop :=
  ∀ (A B : Domain), 2 ≤ B.dim →
    ∃ F G : ℝ, 0 ≤ F ∧ 0 ≤ G ∧ F+G = B.loss (d A B.dim/12) ∧
      ∀ l : ℝ, 0 < l → isotropic A B l ≤ (F + √(F^2 + 4*l^2*F*G))/2

theorem matched (hw : Weighted) (hg : Gradient) : Domain.JointAndMixture := by
  intro A B hq
  obtain ⟨F,G,hf,hg',he,hj⟩ := hg A B hq
  exact ⟨isotropic A B,F,G,hf,hg',he,fun l _ => isotropic_nn A B l,hj,
    fun _ ht => lemma_B4_2 hw A B hq ht⟩

theorem comparison (hw : Weighted) (hg : Gradient) : Domain.BalanceEstimate :=
  balance_all Domain.count_separation (matched hw hg)

end Stacks.Moment
