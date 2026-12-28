-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.ShortChart

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum
open scoped ContDiff
namespace Stacks.Short
variable {d : ℕ} {σ : ℝ}

namespace Problem
variable (P : Problem d σ)

theorem change (hs : 0 < σ) (f : Euc d → ℝ) :
    (∫ u in P.domainInUnits, f (P.map u)) =
      (P.length^d)⁻¹ * ∫ z in P.D, f z := by
  have hr := P.length_pos hs
  have hm : MeasurableSet P.domainInUnits := P.domain.1.measurableSet.preimage P.map_cont.measurable
  rw [← integral_indicator hm,
    ← integral_indicator P.domain.1.measurableSet]
  have he : (P.domainInUnits.indicator fun u => f (P.map u)) = fun u => P.D.indicator f (P.map u) :=
    funext fun u => by
      by_cases hu : P.map u ∈ P.D
      · rw [indicator_of_mem (show u ∈ P.domainInUnits from hu),indicator_of_mem hu]
      rw [indicator_of_notMem (show u ∉ P.domainInUnits from hu),indicator_of_notMem hu]
  change (∫ u, P.domainInUnits.indicator (fun u => f (P.map u)) u) = _
  rw [he]
  unfold map
  rw [Measure.integral_comp_smul volume (fun z => P.D.indicator f (P.a + z)), integral_add_left_eq_self,
    finrank_euclideanSpace_fin,abs_of_pos (inv_pos.mpr (pow_pos hr _)),smul_eq_mul]

theorem normalized (hs : 0 < σ) :
    ∃ T : Patch.Spectrum P.domainInUnits P.freq, deficit T P.cutoff = deficit P.spectrum P.ψ := by
  obtain ⟨T,hT⟩ := P.spectrum.resize P.a (P.length_pos hs)
  change Patch.Spectrum P.domainInUnits P.freq at T
  have he (u) : T.ρ u = P.length^d * P.spectrum.ρ (P.map u) := hT u
  have hh : (∫ u in P.domainInUnits, P.cutoff u ^ 2 * T.ρ u) =
      ∫ z in P.D, P.ψ z ^ 2 * P.spectrum.ρ z := by
    simp_rw [he,show ∀ u, P.cutoff u = P.ψ (P.map u) from fun _ => rfl,
      mul_left_comm _ (P.length^d)]
    rw [integral_const_mul,P.change hs (fun z => P.ψ z^2 * P.spectrum.ρ z),
      mul_inv_cancel_left₀ (pow_ne_zero _ (P.length_pos hs).ne')]
  refine ⟨T,?_⟩
  have hv : (∫ u in P.domainInUnits, P.cutoff u ^ 2) =
      (P.length^d)⁻¹ * ∫ z in P.D, P.ψ z ^ 2 := P.change hs (fun z => P.ψ z ^ 2)
  rw [deficit,deficit,hh,hv,freq,mul_pow]
  have := P.length_pos hs
  field_simp

theorem physical (law : SingleChart d) (hs : 0 < σ) (hl : 20*σ ≤ 1)
    {p : ℕ → Problem d σ} (hD : ∀ j, Stretch.Smooth (p j).domainInUnits) (hu : Uniform p)
    (ht : Tendsto (fun j => (p j).k * (p j).r) atTop atTop) :
    ∃ C : ℝ, ∀ᶠ j in atTop,
      |deficit (p j).spectrum (p j).ψ| ≤ C * ((p j).k*(p j).r)^(d-1) := by
  choose T he using fun j => (p j).normalized hs
  have heq (j) : (p j).freq = σ * ((p j).k*(p j).r) := mul_left_comm _ _ _
  have hq : Tendsto (fun j => (p j).freq) atTop atTop :=
    (ht.const_mul_atTop hs).congr' (Eventually.of_forall fun j => (heq j).symm)
  obtain ⟨C,hC⟩ := normalized_deficit T law hs hl hD hu hq
  refine ⟨C * σ^(d-1),hC.mono fun j hj => ?_⟩
  rwa [he,heq,mul_pow,← mul_assoc] at hj

end Problem
end Stacks.Short
