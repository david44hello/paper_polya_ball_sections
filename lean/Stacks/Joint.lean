-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.Domains
public import Stacks.JointBound
public import Stacks.JointScore
public import Stacks.JointResolvent
public import Stacks.JointPlancherel

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology Drum
open scoped ENNReal ContDiff BigOperators RealInnerProductSpace

namespace Stacks.Joint

/-! ## Lemma B4.1: Free-resolvent Fourier and gradient estimate -/

/-- Lemma B4.1 with the 1D score positive-part integral supplied as an explicit hypothesis:
for any measurable set `B ⊂ ℝ^q` of finite volume, `s, l > 0`, and smooth Dirichlet trial
`v ∈ C_c^∞(B)`,
`B_s(l) ≤ (F + √(F² + 4 l² F G)) / 2`,
where `F = ∫_B (1 - v)²` and `G = s ∫_B |∇v|²`. -/
theorem freeResolventFourier_le_of_score_input {q : ℕ} {B : Set (Euc q)} {s l : ℝ}
    (hs : 0 < s) (hl : 0 < l)
    (hB_meas : MeasurableSet B) (hB_fin : volume B < ⊤)
    (hscore_input : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      ∫ h : ℝ, max (a + b * h) 0 * scoreDensity h = (a + Real.sqrt (a ^ 2 + b ^ 2)) / 2)
    {v : Euc q → ℝ} (hv : v ∈ testFunctions B) :
    freeResolventFourier B s l ≤
      (lossMass B v +
        Real.sqrt ((lossMass B v) ^ 2 + 4 * l ^ 2 * lossMass B v * lossGrad s B v)) / 2 := by
  obtain ⟨h1w_int, hplanch⟩ := freeResolventFourier_eq_integral_one_sub hs hl hB_meas hB_fin
  rw [hplanch]
  have hφ_mem : quadTest v ∈ testFunctions B := quadTest_mem_testFunctions hv
  obtain ⟨hφw_int, hgrad_int, hweak⟩ := freeResolvent_weak_eq hs hl hB_meas hB_fin hφ_mem
  have hv_diff : ∀ u ∈ B, DifferentiableAt ℝ v u :=
    fun u _ => (hv.1.differentiable (by simp)) u
  have hv_meas : AEStronglyMeasurable (fun u => 1 - v u) (volume.restrict B) :=
    (continuous_const.sub hv.1.continuous).aestronglyMeasurable
  have hgrad_meas : AEStronglyMeasurable (gradSq v) (volume.restrict B) :=
    (continuous_gradSq_of_testFunctions hv).aestronglyMeasurable
  have hF_int : IntegrableOn (fun u => (1 - v u) ^ 2) B :=
    integrableOn_one_sub_sq_of_testFunctions hB_fin hv
  have hG_int : IntegrableOn (gradSq v) B :=
    (integrable_gradSq_of_testFunctions hv).integrableOn
  refine resolvent_deficit_le_of_weak_and_score
    hs hl hB_meas hv_diff hv_meas hgrad_meas hF_int hG_int
    h1w_int hφw_int hgrad_int hweak
    (mixDensity q s l) (shiftedIndicator B) (scoreVar s l)
    (integrable_mixDensity hs hl)
    (ae_mixDensity_nonneg hs hl)
    (integral_mixDensity hs hl) ?_
  refine ae_of_all _ fun u => ?_
  refine ⟨(freeResolvent_bounds hs hl hB_meas u).1,
    integrable_shiftedIndicator_mixDensity hs hl hB_meas u,
    ae_of_all _ fun p => shiftedIndicator_bounds B u p,
    rfl, fun e he => ?_⟩
  refine ⟨integrable_scoreVar_mixDensity hs hl e,
    integral_scoreVar_mixDensity hs hl e,
    integrable_shiftedIndicator_scoreVar_mixDensity hs hl hB_meas u e,
    freeResolvent_score_deriv hs hl hB_meas hB_fin u e,
    fun a b ha hb => ?_⟩
  -- Reduce the `q`-dimensional score integral to `hscore_input` via marginalization + Fubini
  rw [integral_posPart_scoreVar_eq_scoreDensity hs hl he a b]
  exact hscore_input a b ha hb

/-- Unconditional Lemma B4.1 for any measurable set `B ⊂ ℝ^q` of finite volume, `s, l > 0`,
and smooth Dirichlet trial `v ∈ C_c^∞(B)`:
`B_s(l) ≤ (F + √(F² + 4 l² F G)) / 2`. -/
theorem freeResolventFourier_le {q : ℕ} {B : Set (Euc q)} {s l : ℝ}
    (hs : 0 < s) (hl : 0 < l)
    (hB_meas : MeasurableSet B) (hB_fin : volume B < ⊤)
    {v : Euc q → ℝ} (hv : v ∈ testFunctions B) :
    freeResolventFourier B s l ≤
      (lossMass B v +
        Real.sqrt ((lossMass B v) ^ 2 + 4 * l ^ 2 * lossMass B v * lossGrad s B v)) / 2 :=
  freeResolventFourier_le_of_score_input hs hl hB_meas hB_fin
    (fun a b _ _ => integral_posPart_scoreDensity a b) hv

/-- Lemma B4.1 specialized to an admissible open drum `B : Stacks.Domain` with the 1D score
positive-part integral supplied as an explicit input hypothesis. -/
theorem domain_freeResolventFourier_le_of_score_input (B : Stacks.Domain) {s l : ℝ}
    (hs : 0 < s) (hl : 0 < l)
    (hscore_input : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      ∫ h : ℝ, max (a + b * h) 0 * scoreDensity h = (a + Real.sqrt (a ^ 2 + b ^ 2)) / 2)
    {v : Euc B.dim → ℝ} (hv : v ∈ testFunctions B.carrier) :
    freeResolventFourier B.carrier s l ≤
      ((∫ x in B.carrier, (1 - v x) ^ 2) +
        Real.sqrt ((∫ x in B.carrier, (1 - v x) ^ 2) ^ 2 +
          4 * l ^ 2 * (∫ x in B.carrier, (1 - v x) ^ 2) * (s * energy v))) / 2 := by
  have h := freeResolventFourier_le_of_score_input hs hl
    B.good.1.measurableSet B.good.2.2 hscore_input hv
  rwa [lossGrad_eq_mul_energy s hv, lossMass] at h

/-- Unconditional Lemma B4.1 specialized to an admissible open drum `B : Stacks.Domain`,
expressed directly in terms of `∫_{B} (1 - v)²` and `s * Drum.energy v` matching `B.loss s`. -/
theorem domain_freeResolventFourier_le (B : Stacks.Domain) {s l : ℝ}
    (hs : 0 < s) (hl : 0 < l)
    {v : Euc B.dim → ℝ} (hv : v ∈ testFunctions B.carrier) :
    freeResolventFourier B.carrier s l ≤
      ((∫ x in B.carrier, (1 - v x) ^ 2) +
        Real.sqrt ((∫ x in B.carrier, (1 - v x) ^ 2) ^ 2 +
          4 * l ^ 2 * (∫ x in B.carrier, (1 - v x) ^ 2) * (s * energy v))) / 2 := by
  have h := freeResolventFourier_le hs hl B.good.1.measurableSet B.good.2.2 hv
  rwa [lossGrad_eq_mul_energy s hv, lossMass] at h

/-- Lemma B4.1 in the exact parameter regime `d ≥ q ≥ 2`, `s = d / 12`, `l > 0` of Section B4. -/
theorem lemma_B4_1 (B : Stacks.Domain) {d : ℕ}
    (_hq : 2 ≤ B.dim) (hdq : B.dim ≤ d)
    {l : ℝ} (hl : 0 < l)
    {v : Euc B.dim → ℝ} (hv : v ∈ testFunctions B.carrier) :
    freeResolventFourier B.carrier ((d : ℝ) / 12) l ≤
      ((∫ x in B.carrier, (1 - v x) ^ 2) +
        Real.sqrt ((∫ x in B.carrier, (1 - v x) ^ 2) ^ 2 +
          4 * l ^ 2 * (∫ x in B.carrier, (1 - v x) ^ 2) * (((d : ℝ) / 12) * energy v))) / 2 := by
  have hd_pos : 0 < (d : ℝ) / 12 := by
    have h1 : 1 ≤ d := B.hd.trans hdq
    positivity
  exact domain_freeResolventFourier_le B hd_pos hl hv

end Stacks.Joint
end