-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.MomentLawScalar

@[expose] public section
noncomputable section

open MeasureTheory Real Set
open scoped ENNReal

namespace Stacks.Moment

open Stacks.Scalar

variable {q : ℕ}

/-- The actual scale mixture and chord law realize all four moment inputs
in the proof of Proposition B5.1. -/
theorem mixtureMoments (hq : 2 ≤ q) : MixtureMoments q (chordLaw q) rho :=
  ⟨chordLaw_inv hq, chordLaw_mean hq, rho_inv_scale.2, rho_scale.2⟩

theorem mixture_integrable (hq : 2 ≤ q) :
    Integrable (fun h : ℝ => |h|⁻¹) (chordLaw q) ∧
    Integrable (fun h : ℝ => |h|) (chordLaw q) ∧
    Integrable (fun r : ℝ => (√r)⁻¹) rho ∧ Integrable Real.sqrt rho :=
  ⟨chordLaw_inv_integrable hq, chordLaw_mean_integrable hq, rho_inv_scale.1, rho_scale.1⟩

theorem mixture_ell_pos (A : Domain) (hq : 2 ≤ q) {t : ℝ} (ht : 0 < t) :
    ∀ᵐ h ∂chordLaw q, ∀ᵐ r ∂rho, 0 < ell A q t h r := by
  filter_upwards [chordLaw_ae_pos q] with h hh
  filter_upwards [rho_ae_pos] with r hr
  rw [ell_eq A hq ht]
  have := factor_pos A hq
  positivity

theorem mixture_mass (A : Domain) (q : ℕ) :
    mu A q (chordLaw q) rho (fun _ => 1) = 5.5192 * M A q 0 := by
  rw [mu_mass, chordLaw_mass, one_mul, rho_mass]

/-- At unit frequency the two normalized moments now use the concrete
measures, with no hypotheses on their moments. -/
theorem concrete_moments (A : Domain) (hq : 2 ≤ q) :
    let u := mu A q (chordLaw q) rho (fun l => l) / R A q
    let v := mu A q (chordLaw q) rho (fun l => l⁻¹) / R A q
    M A q 0 ≤ 1 - x A q ∧
    u ^ 2 ≤ (if q = 2 then 610 else 691) ∧
    u * v ≤ (if q = 2 then 74 else 52) :=
  mu_moments A hq (mixtureMoments hq)

end Stacks.Moment
end
