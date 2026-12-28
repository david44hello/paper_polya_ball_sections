-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.MicroSignal

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Packets Stacks.FreeWave Metric
open scoped ContDiff RealInnerProductSpace FourierTransform
namespace Stacks.Micro
variable {d : ℕ} {D : Set (Euc d)} {k : ℝ} (S : Patch.Spectrum D k)
    {v : Euc d → ℝ} {w : Euc d} {A : ℝ}

theorem to_point {g : ℕ → Euc d → ℂ} {r : ℕ → ℝ} {p : ℕ → Euc d}
    (hr : Tendsto r atTop atTop)
    (hg : ∀ j, Continuous (g j))
    {C : ℝ} (hC : 0 < C) (hl : ∀ j x y, ‖g j x - g j y‖ ≤ C * dist x y)
    (he : Tendsto (fun j => ∫ y in ball (p j) (r j), ‖g j y‖^2) atTop (𝓝 0)) :
    Tendsto (fun j => g j (p j)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let s := (ε/2)/C
  have hs : 0 < s := by unfold s;positivity
  have hm : 0 < volume.real (ball (0 : Euc d) s) := ENNReal.toReal_pos
    (measure_ball_pos _ _ hs).ne' isBounded_ball.measure_lt_top.ne
  filter_upwards [hr.eventually_ge_atTop s,
    he.eventually_lt_const (mul_pos hm (sq_pos_of_pos (half_pos hε)))] with j hj h
  rw [dist_zero_right]
  by_contra! hn
  have hi : IntegrableOn (fun x => ‖g j x‖^2) (ball (p j) (r j)) :=
    (((hg j).norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall
  have hu := setIntegral_mono_set hi (.of_forall fun _ => sq_nonneg _)
    (ae_of_all _ (show ∀ x, x ∈ ball (p j) s → x ∈ ball (p j) (r j) from
      fun _ hx => ball_subset_ball hj hx))
  have ht : (∫ _ in ball (p j) s, (ε/2)^2) ≤ ∫ y in ball (p j) s, ‖g j y‖^2 := by
    refine setIntegral_mono_on (integrableOn_const isBounded_ball.measure_lt_top.ne)
      (hi.mono_set (ball_subset_ball hj)) measurableSet_ball ?_
    intro y hy
    have ha := (hl j y (p j)).trans
      (mul_le_mul_of_nonneg_left (mem_ball.mp hy).le hC.le)
    rw [show C*s=ε/2 from mul_div_cancel₀ _ hC.ne'] at ha
    refine pow_le_pow_left₀ (by positivity) ?_ _
    linarith [norm_sub_norm_le (g j (p j)) (g j y),norm_sub_rev (g j y) (g j (p j))]
  rw [setIntegral_const,smul_eq_mul,Measure.addHaar_real_ball_center] at ht
  exact h.not_ge (ht.trans hu)

end Stacks.Micro
