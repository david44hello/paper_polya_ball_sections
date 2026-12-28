-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Stacks.SpectralMeasure
public import Drum.Proofs.Axial

@[expose] public noncomputable section
open MeasureTheory Set Drum Real
namespace Stacks.Moment

/-- Lemma B3.1 in the chosen coordinate directions. -/
theorem weighted : Weighted := weighted_of_sharp Drum.sharpCount_proof

def jointBound (l : ℝ) (v : ℝ × ℝ) :=
  (v.1 + √(v.1^2 + 4*l^2*v.1*v.2))/2

/-- A single pair of costs works simultaneously for every length. The
proof minimizes the sum over the closure of the two costs of smooth trials. -/
theorem trial_limit (B : Domain) {s : ℝ} (hs : 0 < s) (Y : ℝ → ℝ)
    (hb : ∀ v ∈ testFunctions B.carrier, ∀ l : ℝ, 0 < l →
      Y l ≤ jointBound l ((∫ x in B.carrier, (1-v x)^2),s * energy v)) :
    ∃ F G : ℝ, 0 ≤ F ∧ 0 ≤ G ∧ F+G = B.loss s ∧
      ∀ l : ℝ, 0 < l → Y l ≤ (F + √(F^2 + 4*l^2*F*G))/2 := by
  let val := fun v : Euc B.dim → ℝ => ((∫ x in B.carrier, (1-v x)^2),s * energy v)
  let C := val '' (testFunctions B.carrier : Set (Euc B.dim → ℝ))
  let T := fun p : ℝ × ℝ => p.1 + p.2
  let F := fun p : ℝ × ℝ => 0 ≤ p.1 ∧ 0 ≤ p.2
  have cont : Continuous T := continuous_fst.add continuous_snd
  have hc : ∀ p ∈ C, F p := by
    rintro _ ⟨v,_,rfl⟩
    exact ⟨integral_nonneg fun _ => sq_nonneg _, mul_nonneg hs.le (energy_nonneg v)⟩
  have hnn : ∀ p ∈ closure C, F p := by
    have hclosed : IsClosed {p | F p} :=
      (isClosed_le continuous_const continuous_fst).inter (isClosed_le continuous_const continuous_snd)
    exact fun p hp => closure_minimal (fun p hp => hc _ hp) hclosed hp
  let w := val 0
  let K := closure C ∩ {p | T p ≤ T w}
  have hclosed : IsClosed K := isClosed_closure.inter (isClosed_le cont continuous_const)
  have hw : w ∈ K :=
    ⟨subset_closure ⟨0,(testFunctions B.carrier).zero_mem,rfl⟩,show T w ≤ T w from le_rfl⟩
  have hcompact : IsCompact K := by
    apply (isCompact_Icc (a := (0:ℝ × ℝ)) (b := (T w,T w))).of_isClosed_subset hclosed
    intro p hp
    obtain ⟨h1,h2⟩ := hnn p hp.1
    have hu : p.1 + p.2 ≤ T w := hp.2
    exact ⟨⟨h1,h2⟩,show p.1 ≤ T w ∧ p.2 ≤ T w from ⟨by linarith,by linarith⟩⟩
  obtain ⟨p,hp,hmin⟩ := hcompact.exists_isMinOn ⟨w,hw⟩ cont.continuousOn
  obtain ⟨h1,h2⟩ := hnn p hp.1
  refine ⟨p.1,p.2,h1,h2,le_antisymm ?_ ?_,?_⟩
  · apply Drum.le_loss
    intro v hv
    change T p ≤ T (val v)
    rcases le_total (T (val v)) (T w) with h | h
    · exact hmin ⟨subset_closure ⟨v,hv,rfl⟩,h⟩
    · exact (hmin hw).trans h
  · have hsub : C ⊆ {p | B.loss s ≤ T p} := by
      rintro _ ⟨v,hv,rfl⟩
      exact Drum.loss_le_cost hs.le hv
    exact closure_minimal hsub (isClosed_le continuous_const cont) hp.1
  · intro l hl
    have hsub : C ⊆ {p | Y l ≤ jointBound l p} := by
      rintro _ ⟨v,hv,rfl⟩
      exact hb v hv l hl
    exact closure_minimal hsub (isClosed_le continuous_const
      (show Continuous (jointBound l) by unfold jointBound; fun_prop)) hp.1

end Stacks.Moment
