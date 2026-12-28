-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PacketFree

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.FreeWave Stacks.Edges Stacks.Patch.Spectrum
open scoped RealInnerProductSpace FourierTransform
namespace Stacks.Packets
variable {d : ℕ} {D : Set (Euc d)} {k : ℝ} (S : Patch.Spectrum D k)
    {v : Euc d → ℝ} {f : ℝ → ℝ} {a : ℝ}

open Metric
variable {c : Euc d} {δ A : ℝ}

theorem local_ball (hv : v ∈ testFunctions univ) (hs : tsupport v ⊆ closedBall c δ)
    (hd : closedBall c (δ+Real.sqrt d*A) ⊆ D) : LocalSolution S v A := by
  intro t ht j
  have h := wave_test S.dim hv t
  refine weak S j ⟨h.1,h.2.1,?_⟩
  refine subset_trans (closure_minimal ?_ isClosed_closedBall) hd
  intro x hx
  rw [mem_closedBall]
  apply le_of_not_gt
  intro he
  apply hx
  apply zero_here S.dim hv
  intro y hy
  apply image_eq_zero_of_notMem_tsupport
  intro hm
  linarith [mem_closedBall.mp (hs hm),dist_triangle x y c,dist_comm x y,
    mul_le_mul_of_nonneg_left ht.le (Real.sqrt_nonneg d)]

theorem echo_free (hv : v ∈ testFunctions univ) (hs : tsupport v ⊆ closedBall c δ)
    (hd : closedBall c (δ+Real.sqrt d*A) ⊆ D) {t : ℝ} (ht : |2*π*t| < A) :
    echo S v t = freeEcho v t := by
  have hp := lt_of_le_of_lt (abs_nonneg _) ht
  have hu : v ∈ testFunctions D := ⟨hv.1,hv.2.1,hs.trans ((closedBall_subset_closedBall
    (le_add_of_nonneg_right (show 0 ≤ Real.sqrt d*A by positivity))).trans hd)⟩
  have he := evolve_mode S hv (v := v) (fun _ _ => rfl) (local_ball S hv hs hd) ht
  rw [free_echo hv,echo,correlation,← quadratic S hu (wave_test S.dim hv _)
    (a := fun j => Real.cos (angle D (2*π*t) j)) he]
  exact tsum_congr fun j => by rw [sq,← mul_assoc];rfl

theorem form_free (hv : v ∈ testFunctions univ) (hs : tsupport v ⊆ closedBall c δ)
    (hd : closedBall c (δ+Real.sqrt d*A) ⊆ D) (hf : Edges.Test f a) (hr : Rapid f)
    (ha : 2*π*a < A) : form S v f = freeForm v f := by
  rw [form_time S hv hf hr, free_form_time hv hf hr]
  refine integral_congr_ae (.of_forall fun t => ?_)
  dsimp only
  rcases le_or_gt |t| a with h|h
  · have ht : |2*π*t| < A := by
      rw [abs_mul,abs_of_pos (by positivity : 0 < 2*π)]
      exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_lt ha
    rw [echo_free S hv hs hd ht]
  rw [(time_data hf hr).2.2 t h,zero_mul,zero_mul]

end Stacks.Packets
