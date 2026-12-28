-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.ShortTest

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Metric
open scoped ContDiff
namespace Stacks.Short
variable {d : ℕ} {D : Set (Euc d)} {k : ℝ} {η : Euc d → ℝ}

def deficit (S : Patch.Spectrum D k) (η : Euc d → ℝ) :=
  (∫ x in D, η x ^ 2 * S.ρ x) - Stretch.c d * k^d * (∫ x in D, η x ^ 2)

theorem deficit_eq (S : Patch.Spectrum D k) (hc : Continuous η) (hb : ∀ x, η x^2 ≤ 1) :
    deficit S η = ∫ x in D, η x^2 * (S.ρ x - Stretch.c d * k^d) := by
  have hi (x) : ‖η x ^ 2‖ ≤ 1 := by rw [Real.norm_of_nonneg (sq_nonneg _)];exact hb _
  have hj := S.integrable.bdd_mul (hc.pow 2).aestronglyMeasurable (.of_forall hi)
  have hh := (integrableOn_const (μ := volume) (C := Stretch.c d * k^d)
    S.domain.2.2.ne).bdd_mul (hc.pow 2).aestronglyMeasurable (.of_forall hi)
  change Integrable (fun x => η x ^ 2 * S.ρ x) at hj
  change IntegrableOn (fun x => η x^2 * (Stretch.c d * k^d)) D at hh
  simp only [deficit,mul_sub]
  rw [integral_sub hj.integrableOn hh,integral_mul_const,mul_comm (Stretch.c d * k^d)]

variable {r : ℝ} (N : Patch.Net (closedBall (0 : Euc d) 5) (fun _ => r))

theorem reassemble (S : Patch.Spectrum D k) (hc : Continuous η) (hb : ∀ x, η x^2 ≤ 1)
    (hs : tsupport η ⊆ ball 0 5) :
    deficit S η = ∑ i, deficit S (fun x => N.ψ i x * η x) := by
  have h (i : Fin N.n) (x) : (N.ψ i x * η x)^2 ≤ 1 := by
    rw [mul_pow]
    exact (mul_le_of_le_one_left (sq_nonneg _) (N.bound i x)).trans (hb x)
  have ht (i : Fin N.n) : Continuous (fun x => N.ψ i x * η x) := (N.smooth i).continuous.mul hc
  have hi (i : Fin N.n) : IntegrableOn (fun x =>
      (N.ψ i x * η x)^2 * (S.ρ x - Stretch.c d * k^d)) D := by
    refine (S.integrable.integrableOn.sub (integrableOn_const S.domain.2.2.ne)).bdd_mul (c := 1)
      ((ht i).pow 2).aestronglyMeasurable (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact h i x
  rw [deficit_eq S hc hb]
  simp_rw [fun i => deficit_eq S (ht i) (h i)]
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  by_cases hx : η x = 0
  · simp [hx]
  have hm := N.unity x (ball_subset_closedBall (hs (subset_tsupport _ hx)))
  simp_rw [mul_pow,← Finset.sum_mul,hm,one_mul]

end Stacks.Short
