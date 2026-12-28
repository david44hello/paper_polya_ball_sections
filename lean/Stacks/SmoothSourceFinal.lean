-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.SmoothSources
public import Stacks.SmoothAssemble

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Packets Stacks.Edges Metric
open scoped ContDiff ENNReal
namespace Stacks.Short
variable {d : ℕ} {σ : ℝ} {P : ℕ → Problem d σ}

variable {D : ℕ → Set (Euc d)} {q : ℕ → ℝ} {v : ℕ → Euc d → ℝ}
  (S : ∀ j, Patch.Spectrum (D j) (q j))

theorem LocalMeans.sum (H : LocalMeans d) (hd : 2 ≤ d) (hs : 0 < σ) (hl : 20*σ ≤ 1)
    (h : Problem.Uniform P) (hD : ∀ j, Stretch.Smooth (P j).domainInUnits)
    (T : ∀ j, Patch.Spectrum (P j).domainInUnits (P j).freq) :
    FirstMean T (fun j => (P j).cutoff) := by
  obtain ⟨r,hr,hg⟩ := h.graphs hs hl
  obtain ⟨N⟩ := Patch.select (r := fun _ => r/10) (isCompact_closedBall (0 : Euc d) 5)
    (fun _ _ => by positivity)
  let v := fun i j x => N.ψ i x * (P j).cutoff x
  have hm (i : Fin N.n) : FirstMean T (v i) := by
    have ha : ‖N.c i‖ ≤ 21/4 := by
      have hh := mem_closedBall.mp (N.mem i)
      rw [dist_zero_right] at hh
      linarith
    apply H hd (N.c i) r hr _ _ _ _ hD (hg _ ha)
    · exact fun j => (N.smooth i).mul (P j).cutoff_smooth
    · intro j x
      unfold v
      rw [mul_pow]
      exact (mul_le_of_le_one_left (sq_nonneg _) (N.bound i x)).trans ((P j).bound _)
    · intro j
      exact tsupport_mul_subset_left.trans ((N.support i).trans
        (ball_subset_ball (by change 5*(r/10) ≤ r/2;linarith)))
    exact Problem.control_cutoff hs h (N.smooth _)
  unfold FirstMean at hm
  choose C hC hu using hm
  have hh : 0 ≤ ∑ i, C i := Finset.sum_nonneg (fun i _ => (hC i).le)
  refine ⟨(∑ i, C i)+1,by positivity,?_⟩
  filter_upwards [eventually_all.mpr hu] with j hj t ht
  change |meanError (T j) (P j).cutoff t| ≤ _
  rw [mean_split N (T j) hd (hD j) (P j).cutoff_smooth.continuous
    (fun x => (P j).bound _) ((P j).cutoff_support hs)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have ha (i) : C i ≤ t := (Finset.single_le_sum (f := C) (fun l _ => (hC l).le)
    (Finset.mem_univ i)).trans (by linarith)
  refine (Finset.sum_le_sum (fun i _ => hj i t (ha i))).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (by linarith : 0 ≤ t) _)

theorem on_charts (hd : 2 ≤ d) (hp : LocalProjectors d) (hm : LocalMeans d) :
    ShortEstimates d := by
  intro σ hs hl p hu hD T
  exact ⟨hp.windows hd hs hl hu hD T,hm.sum hd hs hl hu hD T⟩

theorem smooth_models (hd : 2 ≤ d) (iv : LocalDirichlet d) (hp : LocalProjectors d)
    (hm : LocalMeans d) (hw : PacketPropagation d) : Stretch.ModelEstimates d :=
  packet_models hd iv (on_charts hd hp hm) hw

end Stacks.Short
