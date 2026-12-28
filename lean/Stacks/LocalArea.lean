-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.LocalWall

@[expose] public noncomputable section
open Drum Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace Stacks.Stretch
open Slabs LocalCount

variable {d : ℕ} {σ L : ℝ} {U B : Set (Euc (d+1))} {f : Euc (d+1) → ℝ}

theorem Collar.graph_bound (H : Collar U f B L) (hs : 0 < σ) (hl : 20 * σ * (1+L) ≤ 1)
    {a : Euc (d+1)} (ha : a ∈ closure U) :
    (μH[(d:ℝ)] (frontier U ∩ Metric.ball a (5*σ*gauge f a))).toReal ≤
      (2:ℝ)^d * (gauge f a ^ d * unitWall d) := by
  let S := frontier U ∩ Metric.ball a (5*σ*gauge f a)
  rcases S.eq_empty_or_nonempty with he | ⟨z,hz⟩
  · change (μH[(d:ℝ)] S).toReal ≤ _
    rw [he,measure_empty,ENNReal.toReal_zero]
    unfold gauge unitWall
    positivity
  let g := (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ f a)
  have hg : InnerProductSpace.toDual ℝ _ g = fderiv ℝ f a :=
    (InnerProductSpace.toDual ℝ _).apply_symm_apply _
  have hn : ‖g‖ = ‖fderiv ℝ f a‖ := (InnerProductSpace.toDual ℝ _).symm.norm_map _
  have hp := gauge_pos H.defines ha
  have hgp : 0 < ‖g‖ := by
    rw [hn]
    exact (half_pos hp).trans_le (H.near_wall hs hl ha hz.1 (Metric.mem_ball.mp hz.2).le)
  have he : ‖‖g‖⁻¹ • g‖ = 1 := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hgp.ne']
  obtain ⟨F,hF⟩ := chart_of_unit he
  have hsmall : 5 * σ ≤ 1 := by linarith [mul_nonneg hs.le H.nonneg]
  refine projected hp (inter_subset_right.trans (Metric.ball_subset_ball
    (mul_le_of_le_one_left hp.le hsmall))) F ?_
  intro x hx y hy
  have h := H.flatness hl hs ha hx.1 hy.1 (Metric.mem_ball.mp hx.2).le (Metric.mem_ball.mp hy.2).le
  rw [← hn,← hg,InnerProductSpace.toDual_apply_apply] at h
  have hδ : |height F x - height F y| ≤ dist x y / 2 := by
    rw [hF,hF,← inner_sub_right,real_inner_smul_left,abs_mul,abs_of_pos (inv_pos.mpr hgp),
      inv_mul_le_iff₀ hgp]
    linarith
  have hh := pow_le_pow_left₀ (abs_nonneg _) hδ 2
  rw [sq_abs] at hh
  nlinarith [dist_sq F x y,dist_nonneg (x := base F x) (y := base F y)]

theorem squared {p : ℕ} {V : Set (Euc p)} {μ : Measure (Euc p)} {ψ : Euc p → ℝ}
    (h : ∀ z, ψ z ^ 2 ≤ 1) (hi : IntegrableOn (fun z => ψ z ^ 2) V μ)
    {S : Set (Euc p)} (hs : MeasurableSet S) (ht : tsupport ψ ⊆ S)
    (hf : μ (V ∩ S) ≠ ⊤) :
    (∫ z in V, ψ z ^ 2 ∂μ) ≤ (μ (V ∩ S)).toReal := by
  have hle (z) : ψ z ^ 2 ≤ S.indicator (fun _ => (1:ℝ)) z := by
    by_cases hz : z ∈ S
    · rw [indicator_of_mem hz]
      exact h z
    · have he : ψ z = 0 := image_eq_zero_of_notMem_tsupport (fun h => hz (ht h))
      simp [he,hz]
  have hI : IntegrableOn (S.indicator (fun _ => (1:ℝ))) V μ :=
    (integrable_indicator_iff hs).mpr (integrableOn_const (by rwa [Measure.restrict_apply hs,
      inter_comm]))
  have hl := integral_mono hi hI hle
  rw [setIntegral_indicator hs,setIntegral_const,smul_eq_mul,mul_one] at hl
  exact hl

namespace Grid
variable {G C : ℝ} {x : Test d} (Q : Grid x L G C σ)

theorem wall (i : Fin Q.frame.net.n) :
    Q.frame.partition.wallMass i ≤
      unitBallVol (d-1) * unitWall (d-1) * (Q.frame.radius i)^(d-1) := by
  cases d with
  | zero => have := x.hd; omega
  | succ m =>
    have hh := (x.pull_collar Q.data.collar).graph_bound Q.size.pos Q.size.small (Q.frame.net.mem i)
    rw [← Q.radius_eq] at hh
    have hs : tsupport (Q.frame.partition.ψ i) ⊆
        Metric.ball (Q.frame.net.c i) (5*σ*Q.frame.radius i) := by
      rw [mul_assoc,← congrArg (· * Q.frame.radius i) Q.factor]
      exact Q.frame.net.support i
    have hl := squared (Q.frame.net.bound i) (Q.frame.partition.wall i)
      Metric.isOpen_ball.measurableSet hs
      (measure_ne_top_of_subset inter_subset_left (wall_finite x Q.frame.smooth).ne)
    unfold Partition.wallMass
    refine (mul_le_mul_of_nonneg_left (hl.trans hh) (div_nonneg ENNReal.toReal_nonneg
      (by positivity))).trans_eq ?_
    simp only [Nat.add_sub_cancel]
    field_simp
    unfold unitBallVol
    ring

end Grid
end Stacks.Stretch
