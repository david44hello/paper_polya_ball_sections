-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.SmoothLow

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Metric Stacks.Packets
open scoped ContDiff
namespace Stacks.Short
variable {d : ℕ} {σ : ℝ} {P : ℕ → Problem d σ}

theorem LocalSlices.windows (H : LocalSlices d) (hd : 2 ≤ d)
    (hs : 0 < σ) (hl : 20*σ ≤ 1) (h : Problem.Uniform P)
    (hD : ∀ j, Stretch.Smooth (P j).domainInUnits)
    (T : ∀ j, Patch.Spectrum (P j).domainInUnits (P j).freq) : UnitEstimate T := by
  obtain ⟨r,hr,hg⟩ := h.graphs hs hl
  let K := closedBall (0 : Euc d) (41/8)
  obtain ⟨N⟩ := Patch.select (K := K) (r := fun _ => r/10) (isCompact_closedBall _ _)
    (fun _ _ => by positivity)
  have he (i : Fin N.n) := H.unit hd (N.c i) hr _ _ T hD
    (hg _ (by
      have h₁ := mem_closedBall.mp (N.mem i)
      rw [dist_zero_right] at h₁
      linarith))
  choose C hC hB using he
  refine ⟨∑ i, C i,Finset.sum_nonneg (fun i _ => hC i),?_⟩
  filter_upwards [eventually_all.mpr hB] with j hj
  filter_upwards [ae_all_iff.mpr hj] with x hx hh
  obtain ⟨i,hi⟩ := N.cover x (by simpa [K,mem_closedBall])
  have hp := hx i (ball_subset_ball (by change 4*(r/10) ≤ r/2;linarith) hi)
  have hm : C i ≤ ∑ i, C i := Finset.single_le_sum (f := C) (fun l _ => hC l) (Finset.mem_univ _)
  exact fun t ht I hI => (hp t ht I hI).trans (mul_le_mul_of_nonneg_right hm (by positivity))

theorem local_bounds (hd : 2 ≤ d) (hp : LocalSlices d) (hm : FrozenLaw d) :
    ShortEstimates d := by
  intro σ hs hl p hu hD T
  exact ⟨hp.windows hd hs hl hu hD T,hm.means.sum hd hs hl hu hD T⟩

end Stacks.Short
