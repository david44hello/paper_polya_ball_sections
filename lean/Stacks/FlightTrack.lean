-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.FlightNearby

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Stacks.Polytope Metric
open scoped RealInnerProductSpace
namespace Stacks.Packets
variable {d M : ℕ} {P : ℕ → Body d M} {c w : Euc d} {t T δ : ℝ}
    {F : ℕ → ℝ → Place d}

theorem Track.route {a A : ℝ} (H : Track P c w T F) (ht : 2*Real.pi*|a| < T)
    (ha : 0 < A)
    (hd : ∀ᶠ j in atTop, closedBall c (A+Real.sqrt d*A) ⊆ (P j).region) :
    ∃ δ, Route P c w δ a := by
  let L := 2*Real.pi*|a|
  let K := Icc (-L) L ∩ {t : ℝ | A ≤ |t|}
  have hk : IsCompact K := isCompact_Icc.inter_right (isClosed_le continuous_const continuous_abs)
  have hl : ∀ᶠ δ : ℝ in 𝓝 0, ∀ t ∈ K, Admits P c w δ t := by
    refine hk.eventually_forall_of_forall_eventually ?_
    intro t h
    have hu : A ≤ |t| := h.2
    exact H.nearby ((abs_le.mpr h.1).trans_lt ht) (abs_pos.mp (ha.trans_le hu))
  have hh : ∀ᶠ u in 𝓝[>] (0:ℝ), u ∈ Ioo 0 (A/2) := Ioo_mem_nhdsGT (half_pos ha)
  obtain ⟨δ,hδ,h⟩ := (hh.and
    (hl.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨δ,hδ.1,A,by linarith [hδ.2],hd.mono (fun j hj =>
    (closedBall_subset_closedBall (by linarith [hδ.2])).trans hj),?_⟩
  refine .of_forall fun t hh hu => h _ ⟨abs_le.mp ?_,hu⟩
  rw [abs_mul,abs_of_pos (show 0 < 2*Real.pi by positivity)]
  exact mul_le_mul_of_nonneg_left (hh.trans (le_abs_self _)) (by positivity)

end Stacks.Packets
