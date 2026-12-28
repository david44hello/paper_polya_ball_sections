-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.SmoothScale

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Packets Stacks.Edges Metric
open scoped ContDiff ENNReal
namespace Stacks.Short
variable {d : ℕ} {σ : ℝ} {P : ℕ → Problem d σ}

variable {D : Set (Euc d)} {k r : ℝ} {v : Euc d → ℝ}
    (N : Patch.Net (closedBall (0 : Euc d) 5) (fun _ => r))

theorem split_weight {μ : Measure (Euc d)} [IsFiniteMeasure μ] {g : Euc d → ℝ}
    (hi : Integrable g μ) (hc : Continuous v) (hb : ∀ x, v x ^ 2 ≤ 1)
    (hs : tsupport v ⊆ ball 0 5) :
    (∫ x, v x ^ 2 * g x ∂μ) = ∑ i, ∫ x, (N.ψ i x * v x)^2 * g x ∂μ := by
  have hm (i) : Integrable (fun x => (N.ψ i x * v x)^2 * g x) μ := by
    refine hi.bdd_mul (c := 1) (((N.smooth i).continuous.mul hc).pow 2).aestronglyMeasurable
      (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _),mul_pow]
    exact (mul_le_of_le_one_left (sq_nonneg _) (N.bound i x)).trans (hb _)
  rw [← integral_finsetSum _ (fun i _ => hm i)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  by_cases hx : v x = 0
  · simp [hx]
  have he := N.unity x (ball_subset_closedBall (hs (subset_tsupport _ hx)))
  simp_rw [mul_pow,← Finset.sum_mul,he,one_mul]

theorem split_volume {μ : Measure (Euc d)} [IsFiniteMeasure μ]
    (hc : Continuous v) (hb : ∀ x, v x ^ 2 ≤ 1)
    (hs : tsupport v ⊆ ball 0 5) :
    (∫ x, v x ^ 2 ∂μ) = ∑ i, ∫ x, (N.ψ i x * v x)^2 ∂μ := by
  simpa using split_weight N (μ := μ) (integrable_const (1:ℝ)) hc hb hs

theorem split_atom (S : Patch.Spectrum D k) (m : ℕ)
    (hc : Continuous v) (hb : ∀ x, v x ^ 2 ≤ 1) (hs : tsupport v ⊆ ball 0 5) :
    S.atom v m = ∑ i, S.atom (fun x => N.ψ i x * v x) m := by
  haveI : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr S.domain.2.2.ne
  have he (w : Euc d → ℝ) : S.atom w m = ∫ x in D, w x ^ 2 * S.φ m x ^ 2 :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [S.basis.off m x hx])).symm
  simp_rw [he]
  exact split_weight N (S.basis.rep m).lp.integrable_sq.integrableOn hc hb hs

theorem finite_wall (hd : 2 ≤ d) (h : Stretch.Smooth D) :
    μH[((d-1 : ℕ) : ℝ)] (frontier D) < ⊤ := by
  cases d with
  | zero => omega
  | succ d => exact Slabs.surface_finite h

def meanError (S : Patch.Spectrum D k) (v : Euc d → ℝ) (t : ℝ) :=
  (∑ m ∈ (retune S t).active, (t^2-dirichletEig0 D m) * S.atom v m) -
    (2/((d:ℝ)+2)*leading D v*t^(d+2) - 2/((d:ℝ)+1)*second D v*t^(d+1))

theorem mean_split (S : Patch.Spectrum D k) (hd : 2 ≤ d) (h : Stretch.Smooth D)
    (hc : Continuous v) (hb : ∀ x, v x ^ 2 ≤ 1) (hs : tsupport v ⊆ ball 0 5) (t : ℝ) :
    meanError S v t = ∑ i, meanError S (fun x => N.ψ i x * v x) t := by
  haveI : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr S.domain.2.2.ne
  haveI : IsFiniteMeasure ((μH[((d-1:ℕ):ℝ)]).restrict (frontier D)) :=
    isFiniteMeasure_restrict.mpr (finite_wall hd h).ne
  unfold meanError leading second
  rw [split_volume N hc hb hs,split_volume N (μ := (μH[((d-1:ℕ):ℝ)]).restrict (frontier D)) hc hb hs]
  simp only [split_atom N S _ hc hb hs,Finset.sum_sub_distrib,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]

end Stacks.Short
