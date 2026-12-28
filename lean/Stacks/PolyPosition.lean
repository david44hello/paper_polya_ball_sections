-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.Polytope
public import Stacks.Center
public import Stacks.Slabs
public import Stacks.PatchStretch

@[expose] public noncomputable section

open Drum Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace

namespace Stacks.Polytope
open Stretch
variable {d M : ℕ} {P : Body d M} {R k : ℝ}

structure Position (P : Body d M) (k R : ℝ) where
  x : Test d
  freq : x.k = k
  z : Euc d
  member : P.region = translateSet x.D z
  convex : Convex ℝ x.U
  inside : Stretch.ball d ⊆ x.U
  outside : x.U ⊆ Metric.ball 0 R
  large : 1 ≤ R

namespace Position
variable (H : Position P k R)

theorem zero : (0 : Euc d) ∈ H.x.U := H.inside (Metric.mem_ball_self one_pos)

theorem mem (w : Euc d) : w ∈ P.region ↔ w - H.z ∈ H.x.D := by
  rw [H.member]
  rfl

theorem point (w : Euc d) : H.x.A w + H.z ∈ P.region ↔ w ∈ H.x.U := by
  rw [H.mem,add_sub_cancel_right,Test.D,H.x.A.injective.mem_set_image]

theorem lower : H.x.short ≤ P.inradius := by
  refine le_csSup P.radii_bdd ⟨H.x.short_pos,H.z,?_⟩
  intro a ha
  rw [H.mem,Test.D,H.x.A.image_eq_preimage_symm]
  apply H.inside
  rw [Stretch.ball,Metric.mem_ball,dist_zero_right]
  refine (H.x.A.symm.toContinuousLinearMap.le_opNorm _).trans_lt ?_
  refine (mul_le_mul_of_nonneg_right H.x.inverse_bound (norm_nonneg _)).trans_lt ?_
  rw [inv_mul_lt_iff₀ H.x.short_pos,mul_one,← dist_eq_norm]
  exact Metric.mem_ball.mp ha

theorem upper : P.inradius ≤ H.x.short * R := by
  obtain ⟨e,he,hh⟩ := Slabs.enclosure H.x H.outside
  apply csSup_le P.radii_nonempty
  rintro r ⟨hr,a,ha⟩
  by_contra! h
  obtain ⟨t,ht,ht'⟩ := exists_between h
  have hp := (mul_pos H.x.short_pos (zero_lt_one.trans_le H.large)).trans ht
  have hp' : a + t • e ∈ Metric.ball a r := by
    rwa [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,he,mul_one,
      Real.norm_of_nonneg hp.le]
  have hn : a - t • e ∈ Metric.ball a r := by
    rwa [Metric.mem_ball,dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,
      he,mul_one,Real.norm_of_nonneg hp.le]
  have h₁ := (le_abs_self _).trans (hh _ ((H.mem _).mp (ha hp')))
  have h₂ := (neg_le_abs _).trans (hh _ ((H.mem _).mp (ha hn)))
  rw [inner_sub_right,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,he] at h₁
  rw [inner_sub_right,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,he] at h₂
  linarith

theorem diameter : P.diameter ≤ 2 * (Stretch.axis H.x.A 1 * R) := by
  have hd := H.x.hd
  have hv : 0 < Stretch.axis H.x.A 1 := Stretch.axis_pos (by omega) (by omega) _
  have hr := zero_lt_one.trans_le H.large
  have inc : P.region ⊆ Metric.ball H.z (Stretch.axis H.x.A 1 * R) := by
    intro a ha
    obtain ⟨v,hv',he⟩ := (H.mem a).mp ha
    rw [Metric.mem_ball,dist_eq_norm,← he]
    have ht : ‖H.x.A.toContinuousLinearMap‖ ≤ Stretch.axis H.x.A 1 :=
      Bounded.opNorm_le_first _ (by omega)
    exact (H.x.A.toContinuousLinearMap.le_opNorm v).trans_lt
      ((mul_le_mul_of_nonneg_right ht (norm_nonneg v)).trans_lt
        (mul_lt_mul_of_pos_left (by simpa using Metric.mem_ball.mp (H.outside hv')) hv))
  have hb := Metric.diam_mono inc Metric.isBounded_ball
  exact hb.trans (Metric.diam_ball (by positivity))

theorem aspect : P.aspect ≤ 2 * R * H.x.ratio 1 := by
  rw [Body.aspect,Test.ratio,← mul_div_assoc]
  exact (div_le_div_of_nonneg_left Metric.diam_nonneg H.x.short_pos H.lower).trans
    (div_le_div_of_nonneg_right (H.diameter.trans_eq (by ring)) H.x.short_pos.le)

theorem phase : P.phase k = H.x.weight := by
  rw [Body.phase,H.member,vol_translateSet,Test.weight,H.freq]

theorem count_eq : P.N k = Stretch.count H.x.D H.x.k := by
  change Stretch.count P.region k = _
  rw [H.member,count_translate,H.freq]

end Position
end Stacks.Polytope
