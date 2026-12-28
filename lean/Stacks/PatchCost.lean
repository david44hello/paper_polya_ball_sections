-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PatchData
public import Stacks.BoundedVolume

@[expose] public noncomputable section

open Drum Set Metric MeasureTheory
open Classical

namespace Stacks.Stretch
variable {d : ℕ} {L G C σ : ℝ} {x : Test d}

def fraction (d : ℕ) (σ : ℝ) := unitBallVol d * (σ/8)^d

theorem fraction_pos (d : ℕ) (hs : 0 < σ) : 0 < fraction d σ :=
  mul_pos (ENNReal.toReal_pos (Metric.measure_ball_pos volume _ zero_lt_one).ne'
    Metric.isBounded_ball.measure_lt_top.ne) (pow_pos (by positivity) d)

namespace Grid
variable (Q : Grid x L G C σ)

theorem volume (s : Finset (Fin Q.frame.net.n)) :
    vol (Q.union s) = fraction d σ * x.short^d * ∑ i ∈ s, Q.frame.partition.scale i ^ d := by
  have hd := x.hd
  unfold union
  rw [Polytope.full_balls_volume (by omega) s Q.inner Q.frame.radius Q.frame.radius_pos
    (show 0 < σ/8 by have := Q.size.pos; positivity)
    (fun i _ j _ hij => (Q.frame.disjoint hij).mono
      (fun _ hz => (Q.inner_subset i hz).1) (fun _ hz => (Q.inner_subset j hz).1))]
  rw [mul_assoc (fraction d σ)]
  refine congrArg (fraction d σ * ·) ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_pow x.short (Q.frame.partition.scale i) d

theorem strip_volume (s : Finset (Fin Q.frame.net.n)) {t : ℝ} (ht : 0 < t)
    (h : ∀ i ∈ s, Q.frame.partition.scale i ≤ t) :
    vol (Q.union s) ≤ C * vol x.D * (2*t^2) := by
  have hsub : x.A '' strip x.U Q.data.f (2*t^2) ⊆ x.D :=
    image_mono fun _ hz => hz.1
  refine (measureReal_mono (Q.strip_subset s h)
    (x.domain.2.1.subset hsub).measure_lt_top.ne).trans ?_
  let T := x.A.toContinuousLinearMap
  change vol (T '' _) ≤ C * vol (T '' x.U) * _
  rw [Bounded.vol_image,Bounded.vol_image]
  exact (mul_le_mul_of_nonneg_left (Q.data.layer (2*t^2) (by positivity))
    (abs_nonneg T.det)).trans_eq (by ring)

/-- The power d cost of every sublevel family has quadratic decay. -/
theorem packing (s : Finset (Fin Q.frame.net.n)) {t : ℝ} (ht : 0 < t)
    (h : ∀ i ∈ s, Q.frame.partition.scale i ≤ t) :
    ∑ i ∈ s, Q.frame.partition.scale i ^ d ≤
      (2*C / fraction d σ * (vol x.D / x.short^d)) * t^2 := by
  have hs := x.short_pos
  have hp := fraction_pos d Q.size.pos
  apply le_of_mul_le_mul_left _ (mul_pos hp (pow_pos hs d))
  rw [← Q.volume]
  exact (Q.strip_volume s ht h).trans_eq (by field_simp)

/-- The d−1 cost has linear decay by halving the largest scale recursively. -/
theorem cost (s : Finset (Fin Q.frame.net.n)) {t : ℝ} (ht : 0 < t)
    (h : ∀ i ∈ s, Q.frame.partition.scale i ≤ t) :
    ∑ i ∈ s, Q.frame.partition.cost i ≤ (8*C / fraction d σ) * t := by
  have hs := x.short_pos
  have hv := vol_pos x.domain
  have hp := fraction_pos d Q.size.pos
  have hc := Q.size.strip
  have hd := x.hd
  unfold Partition.cost
  rw [← Finset.sum_div, div_le_iff₀ (by positivity)]
  refine (Polytope.edge_sum (by omega) Q.frame.partition.scale Q.frame.partition.positive
    (B := 2*C / fraction d σ * (vol x.D / x.short^d)) (R := t) (by positivity)
    (fun a _ ha _ hb => Q.packing a ha hb) s ht le_rfl h).trans_eq ?_
  ring

theorem small (δ : ℝ) (hδ : 0 < δ) :
    (∑ i, if Q.frame.partition.scale i < δ then Q.frame.partition.cost i else 0) ≤
      (8*C / fraction d σ) * δ := by
  rw [← Finset.sum_filter]
  exact Q.cost _ hδ fun i hi => (Finset.mem_filter.mp hi).2.le

theorem total : ∑ i, Q.frame.partition.cost i ≤ (8*C / fraction d σ) * G :=
  Q.cost _ Q.size.bound (fun i _ => Q.scale_bound i)

/-- Only a volume bound on the retained-scale exceptional union is needed. -/
theorem exceptional (s : Finset (Fin Q.frame.net.n)) {δ ε : ℝ} (hd : 0 < δ)
    (h : ∀ i ∈ s, δ ≤ Q.frame.partition.scale i)
    (hu : vol (Q.union s) ≤ fraction d σ * (δ * ε) * vol x.D) :
    ∑ i ∈ s, Q.frame.partition.cost i ≤ ε := by
  have hs := x.short_pos
  have hv := vol_pos x.domain
  have hp := fraction_pos d Q.size.pos
  have hdim := x.hd
  unfold Partition.cost
  rw [← Finset.sum_div,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (mul_pos (mul_pos hp (pow_pos hs d)) hd)
  rw [mul_assoc,mul_assoc,Finset.mul_sum]
  calc
    _ ≤ fraction d σ * x.short^d * ∑ i ∈ s, Q.frame.partition.scale i^d := by
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine Finset.sum_le_sum fun i hi => ?_
      exact (mul_le_mul_of_nonneg_right (h i hi)
        (pow_pos (Q.frame.partition.positive i) _).le).trans_eq (by
          rw [← pow_succ', Nat.sub_add_cancel (by omega)])
    _ = _ := (Q.volume s).symm
    _ ≤ _ := hu.trans_eq (by field_simp)

end Grid
end Stacks.Stretch
