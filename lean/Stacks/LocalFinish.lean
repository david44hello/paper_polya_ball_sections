-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Stacks.LocalExpansion
public import Stacks.Traces

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff Convolution
namespace Stacks.Local
open Stacks.Causal

theorem localization {L : ℕ} (hl : 1 ≤ L) {R : ℝ} (hr : 0 < R) {f : ℝ → ℝ}
    (hs : Even.Supported R f) (hf : Integrable f) (hw : Sob L f) (he : Interior R L f) :
    ∃ c : Fin L → ℝ, represents R c f := by
  obtain ⟨b,hb,ht⟩ := reduce hf hs hw
  dsimp only at ht
  obtain ⟨c,hc⟩ := Traces.boundary hl hr hb.loc hb.zero (fun φ h => by
    rw [← ht _ h.1 h.compact]
    exact he φ h)
  exact ⟨c,fun ψ hd hk hψ => (ht ψ hd hk).trans (hc ψ hd hk hψ)⟩

/-- The causal inversion and the necessary endpoint regularity in odd
dimensions. Localization uses an ordinary primitive of order L followed
by the weak equation on the interior and integration by parts. -/
theorem inversion (L : ℕ) (hl : 1 ≤ L) (R : ℝ) (hr : 0 < R) (f : ℝ → ℝ)
    (hs : Even.Supported R f) (hf : Integrable f) (hw : Sob L f)
    (he : Interior R L f) :
    ∃ u : ℝ → ℝ, (∀ᵐ y, f y = u (y+R)) ∧
      (∀ j < L, Continuous (iteratedDeriv j u)) ∧
      (u =ᵐ[volume.restrict (Ioi (2*R))] 0) ∧
      ∃ c : Fin L → ℝ, u =ᵐ[volume.restrict (Ioo 0 (2*R))] Odd.expansion c := by
  obtain ⟨c,hc⟩ := localization hl hr hs hf hw he
  obtain ⟨u,hu,hd⟩ := Traces.representative hl hf hw
  obtain ⟨heq,ht,h0,ha⟩ := translate_rep hu hs hd (recovery hr hl hf hs hc)
  exact ⟨shifted R u,heq,ht,h0,signs c,ha⟩

end Stacks.Local
