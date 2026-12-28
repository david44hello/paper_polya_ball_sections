-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.WallMeasure

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Stacks.Edges Stacks.WallCos
open scoped ContDiff

namespace Stacks.Polytope.Sequence
open Sample.Window
variable {d M : ℕ} {P : ℕ → Body (d+1) M} {k : ℕ → ℝ} (S : Sequence P k)
  {φ : ℕ → ℕ} (i : (j : ℕ) → Fin (S.Q (φ j)).net.n)

theorem high_g (hφ : StrictMono φ) {r : ℝ} (hr : 0 < r)
    (hs : Tendsto (fun j => S.size (φ j) (i j)) atTop (𝓝 r)) :
    Tendsto (fun j => k (φ j) * (S.patches (φ j)).g (i j)) atTop atTop := by
  have hl := zero_lt_one.trans_le S.large
  apply tendsto_atTop_mono' _ _
    ((S.limit.comp hφ.tendsto_atTop).atTop_mul_const (div_pos (half_pos hr) hl))
  filter_upwards [hs.eventually_const_lt (half_lt_self hr)] with j hj
  have hp := (S.Q (φ j)).H.x.short_pos
  have hh := (lt_div_iff₀ hp).mp hj
  have hu := (S.Q (φ j)).H.upper
  dsimp only [Function.comp_apply]
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (S.Q _).H.k_pos.le
  rw [← mul_div_assoc,div_le_iff₀ hl]
  exact (mul_le_mul_of_nonneg_right hu (half_pos hr).le).trans
    (by linarith only [mul_le_mul_of_nonneg_right hh.le hl.le])

theorem high_q (hg : Tendsto (fun j => k (φ j) * (S.patches (φ j)).g (i j)) atTop atTop) :
    Tendsto (fun j => q (S.Q (φ j)) (i j)) atTop atTop := by
  refine (hg.const_mul_atTop (factor_bounds S.large).1).congr' (.of_forall fun j => ?_)
  exact mul_left_comm (shrinkFactor S.R) (k (φ j)) ((S.patches (φ j)).g (i j))

theorem limit_difference (A : ∀ j, (S.Q (φ j)).Window (i j))
    (hg : Tendsto (fun j => k (φ j) * (S.patches (φ j)).g (i j)) atTop atTop)
    (ht : Tendsto (fun j => (A j).difference) atTop (𝓝 0)) :
    Tendsto (fun j => S.relative (φ j) (i j)) atTop (𝓝 0) := by
  have hq := S.high_q i hg
  obtain ⟨C,hc,hu⟩ := normal_uniform d
  have hl : Tendsto (fun j => penalty d * C / q (S.Q (φ j)) (i j)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hq
  let E := fun j => (S.patches (φ j)).error (i j) / q (S.Q (φ j)) (i j)^d
  have he : Tendsto E atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hl.eventually (gt_mem_nhds (half_pos hε)),
      Metric.tendsto_nhds.mp ht _ (half_pos hε)] with j hj hj'
    rw [Real.dist_eq] at hj' ⊢
    have hc' : cost (A j).W ≤ C :=
      (hu _ _ _ (S.Q (φ j)).H.slow (i j) (A j).F (A j).a).2.2
    have h₁ := (A j).corrected.trans_lt ((div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hc' (penalty_nonneg d)) (q_pos _ _).le).trans_lt hj)
    exact (abs_sub_le _ _ _).trans_lt ((add_lt_add h₁ hj').trans_eq (add_halves _))
  have hp := pow_pos (factor_bounds S.large).1 d
  have hv := he.const_mul (shrinkFactor S.R ^ d)
  rw [mul_zero] at hv
  refine hv.congr' (.of_forall fun j => ?_)
  unfold E relative
  rw [Nat.add_sub_cancel,q,Sample.radius_eq,mul_left_comm (k (φ j)),mul_pow,
    ← mul_div_assoc,mul_div_mul_left _ _ hp.ne']
  rfl

theorem limit_compare (A : ∀ j, (S.Q (φ j)).Window (i j))
    (hg : Tendsto (fun j => k (φ j) * (S.patches (φ j)).g (i j)) atTop atTop)
    (h : Compare (fun j => measured (S.Q (φ j)) (i j))
      (fun j => (A j).reference) d (fun j => q (S.Q (φ j)) (i j))) :
    Tendsto (fun j => S.relative (φ j) (i j)) atTop (𝓝 0) := by
  have hq := S.high_q i hg
  have ht : Tendsto (fun j => (A j).difference) atTop (𝓝 0) :=
    compare_limit hq (fun j => measured_finite _ _) (fun j => (A j).reference_finite) h
  exact S.limit_difference i A hg ht

end Stacks.Polytope.Sequence
