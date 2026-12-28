-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.HalfScale
public import Stacks.Crude
public import Drum.Proofs.IntervalGrid

@[expose] public noncomputable section
open Drum Set MeasureTheory
namespace Stacks.Domain

variable {A B U : Domain} {k η : ℝ}

/-- Closed count of a finite-volume open subset of the line. -/
theorem line_count (h : B.dim = 1) (t : ℝ) (ht : 0 < t) :
    (dirichletCount B.carrier t : ℝ) ≤ weylConst 0 B.dim * B.size * t ^ ((B.dim : ℝ)/2) := by
  cases B with
  | mk d hd S hS =>
    change d = 1 at h
    subst d
    exact sub_nonneg.mp (intervalGrid_proof S hS t ht)

/-- Integration of the line count. -/
theorem line_upper (h : B.dim = 1) {σ E : ℝ} (hσ : 0 < σ) (hE : 0 < E) :
    B.UpperAt σ E 1 := by
  have hg := layer_gap B.hd B.good hσ hE
  have hn : 0 ≤ ∫ t in (0:ℝ)..E, layer σ E t * countGap B.carrier t := by
    rw [intervalIntegral.integral_of_le hE.le]
    apply setIntegral_nonneg measurableSet_Ioc
    intro t ht
    exact mul_nonneg (mul_nonneg hσ.le (Real.rpow_nonneg (sub_nonneg.mpr ht.2) _))
      (sub_nonneg.mpr (line_count h t ht.1))
  rw [hg.2] at hn
  have hp := mul_pos (weylConst_pos hσ.le B.dim) (Real.rpow_pos_of_pos hE ((B.dim:ℝ)/2+σ))
  have hd := nonneg_of_mul_nonneg_right hn hp
  unfold UpperAt
  rw [one_mul, mul_comm]
  exact (div_le_iff₀ hp).mp (sub_nonneg.mp hd)

/-- A pair of arbitrary line factors has nonnegative count deficit at
every frequency, including the eigenfrequency endpoints. -/
theorem rectangle (hs : U.Separated A B) (hA : A.dim = 1) (hB : B.dim = 1)
    (hk : 0 < k) : 0 ≤ U.deficit k := by
  have hp : 0 < (A.dim:ℝ)/2 := by rw [hA]; norm_num
  have ha := (B.sum_leftOver hp.le).trans
    (line_upper hB hp (sq_pos_of_pos hk))
  unfold Domain.deficit
  rw [sub_nonneg, div_le_iff₀ (mul_pos (weylConst_pos le_rfl _) (pow_pos hk _)), hs.2.2 _ (by positivity)]
  calc
    _ ≤ weylConst 0 A.dim * A.size *
        (∑ j ∈ B.active (k^2), B.leftOver (k^2) j ^ ((A.dim:ℝ)/2)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j hj => line_count hA _ (B.leftOver_bounds hj).1
    _ ≤ _ := by
      apply (mul_le_mul_of_nonneg_left ha
        (mul_pos (weylConst_pos le_rfl _) A.size_pos).le).trans_eq
      rw [hs.2.1, hs.1.1, ← weyl_compose, ← Real.rpow_natCast_mul hk.le, Nat.cast_ofNat,
        show 2 * ((B.dim:ℝ)/2 + (A.dim:ℝ)/2) = ↑(A.dim+B.dim) by push_cast; ring,
        Real.rpow_natCast]
      ring

/-- The second-factor estimate, without any comparison input. -/
theorem reverse_near (hp : 2 ≤ A.dim) (hs : U.Separated A B)
    (hk : 0 < k) (hη : 0 ≤ η) (h : A.NearBound k η) :
    A.size * B.loss (U.time k) - 34 * η * (B.size * A.loss (U.time k)) ≤
      U.deficit k := by
  have hp' : (2:ℝ) ≤ A.dim := by exact_mod_cast hp
  exact reverse_estimate hp hs hk hη h (Crude.riesz_bound B (by linarith) (by positivity))

/-- Section B7, both stability implications, including the line case.
The comparison input is required only if the second dimension is at least two. -/
theorem both_constants (hp : 2 ≤ A.dim) (hs : U.Separated A B) (ht : U.Separated B A)
    (hk : 0 < k) (hη : 0 ≤ η) (hsmall : η ≤ 1/2000) (h : A.NearBound k η)
    (hcomp : 2 ≤ B.dim → U.Comparison A B k) :
    (η = 0 → (B.size * A.loss (U.time k) + A.size * B.loss (U.time k))/17 ≤ U.deficit k) ∧
    (η = 1/2000 → (B.size * A.loss (U.time k) + A.size * B.loss (U.time k))/24 ≤ U.deficit k) := by
  refine stability_constants (mul_pos A.size_pos (B.loss_positive (U.time_pos hk))).le ?_
    (reverse_near hp hs hk hη h)
  by_cases hq : 2 ≤ B.dim
  · exact Or.inl (loss_direction hs hk (hcomp hq))
  have he : B.dim = 1 := by have := B.hd; omega
  exact Or.inr (line_direction hs (Half.line_step_of_near hp ht he hk hη hsmall h
    (line_count he)))

/-- Theorem B1.2, reduced to exact spectral separation and Proposition B5.1
in the applicable orders. All other estimates, including the line case, are derived. -/
theorem theorem_B1_2 (hp : 2 ≤ A.dim) (hs : U.Separated A B) (ht : U.Separated B A)
    (hk : 0 < k) (hab : 2 ≤ B.dim → U.Comparison A B k)
    (hba : 2 ≤ B.dim → U.Comparison B A k) :
    let X := B.size * A.loss (U.time k)
    let Y := A.size * B.loss (U.time k)
    ((∀ u : ℝ, 0 < u → u ≤ k → 0 ≤ A.deficit u) → (X+Y)/17 ≤ U.deficit k) ∧
    ((∀ u : ℝ, 0 < u → u ≤ k → -A.meanDeficit 1 u / 2000 ≤ A.deficit u) →
      (X+Y)/24 ≤ U.deficit k) ∧
    (2 ≤ B.dim → max (X-15*Y) (Y-15*X) ≤ U.deficit k) := by
  refine ⟨fun h => ?_, fun h => ?_, fun hq => ?_⟩
  · have hz : A.NearBound k 0 := fun u hu huk => by simpa using h u hu huk
    exact (both_constants hp hs ht hk le_rfl (by norm_num) hz hab).1 rfl
  · have hz : A.NearBound k (1/2000) := fun u hu huk => by linarith [h u hu huk]
    exact (both_constants hp hs ht hk (by norm_num) le_rfl hz hab).2 rfl
  · exact max_le (loss_direction hs hk (hab hq)) (loss_direction ht hk (hba hq))

end Stacks.Domain
