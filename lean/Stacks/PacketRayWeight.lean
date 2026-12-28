-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PacketMass

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Edges Stacks.Packets Metric Stacks.Edges.Band
open scoped RealInnerProductSpace
namespace Stacks.Polytope.Sample
open Window
variable {d M : ℕ} {P : ℕ → Body (d+1) M} {k R : ℕ → ℝ}
    {Q : ∀ j, Sample (P j) (k j) (R j)} {i : ∀ j, Fin (Q j).net.n}
    (A : ∀ j, (Q j).Window (i j)) {f : ℝ → ℝ} {a b : ℝ}

open Stacks.Slabs Stacks.WallCos

def axisUnit (j : ℕ) := -(P j).normal (A j).j

theorem axis_norm (j : ℕ) : ‖axisUnit A j‖ = 1 := by
  rw [axisUnit,norm_neg,Body.unit]

theorem height_diverges (hQ : Tendsto (fun j => q (Q j) (i j)) atTop atTop)
    {n : Euc (d+1)} (hn : Tendsto (axisUnit A) atTop (𝓝 n))
    (ω : Direction (d+1)) (hw : ⟪n,ω.val⟫ ≠ 0) (s : ℝ) :
    Tendsto (fun j => 1 + height (A j).F ((q (Q j) (i j)+s) • ω.val) ^ 2)
      atTop atTop := by
  have ht : Tendsto (fun j => |⟪axisUnit A j,ω.val⟫|) atTop (𝓝 |⟪n,ω.val⟫|) :=
    (hn.inner tendsto_const_nhds).abs
  have hp := abs_pos.mpr hw
  have hh : Tendsto (fun j => |height (A j).F ((q (Q j) (i j)+s) • ω.val)|)
      atTop atTop := by
    refine tendsto_atTop_mono' _ ?_
      ((tendsto_atTop_add_const_right _ s hQ).atTop_mul_const (half_pos hp))
    filter_upwards [ht.eventually_const_lt (half_lt_self hp),
      hQ.eventually_gt_atTop (-s)] with j hj hq
    rw [(A j).axis,real_inner_smul_right,abs_mul,
      abs_of_pos (by linarith : 0 < q (Q j) (i j)+s)]
    exact mul_le_mul_of_nonneg_left hj.le (by linarith)
  simpa only [Function.comp_apply,sq_abs] using
    tendsto_atTop_add_const_left _ 1 ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hh)

theorem ray_weight (hQ : Tendsto (fun j => q (Q j) (i j)) atTop atTop)
    {n : Euc (d+1)} (hn : Tendsto (axisUnit A) atTop (𝓝 n)) :
    ∀ᵐ ω : Direction (d+1) ∂(volume : Measure (Euc (d+1))).toSphere, ∀ s : ℝ,
      Tendsto (fun j => WallCos.weight (A j).F (A j).V (A j).W ((q (Q j) (i j)+s) • ω.val) -
        (A j).V / (2*π)^(d+1)) atTop (𝓝 0) := by
  have hu : ‖n‖ = 1 := tendsto_nhds_unique hn.norm
    (tendsto_const_nhds.congr' (.of_forall fun j => (axis_norm A j).symm))
  let L := innerₗ (Euc (d+1)) n
  have hp : LinearMap.ker L ≠ ⊤ := by
    intro h
    have hh : n ∈ LinearMap.ker L := by rw [h];trivial
    change ⟪n,n⟫ = 0 at hh
    rw [real_inner_self_eq_norm_sq,hu] at hh
    norm_num at hh
  have ht : ∀ᵐ ω : Direction (d+1) ∂(volume : Measure (Euc (d+1))).toSphere, ⟪n,ω.val⟫ ≠ 0 :=
    ae_iff.mpr (measure_mono_null (fun _ h => not_not.mp h) (directions_null _ hp))
  obtain ⟨C,hC,he⟩ := normal_uniform d
  filter_upwards [ht] with ω hw s
  let t := fun j => height (A j).F ((q (Q j) (i j)+s) • ω.val)
  have hl : Tendsto (fun j => WallCos.transform (A j).W (t j)) atTop (𝓝 0) := by
    refine squeeze_zero_norm ?_ ((tendsto_const_nhds (x := C)).div_atTop
      (height_diverges A hQ hn ω hw s))
    intro j
    rw [Real.norm_eq_abs]
    have hm : cost (A j).W ≤ C := (he _ _ _ (Q j).H.slow (i j) (A j).F (A j).a).2.2
    exact (transform_bound (A j).regular.1 (A j).regular.2 _).trans
      (div_le_div_of_nonneg_right hm (by positivity))
  have h := hl.neg.div_const ((2*π)^(d+1))
  rw [neg_zero,zero_div] at h
  refine h.congr' (.of_forall fun j => ?_)
  dsimp only [WallCos.weight,t]
  ring

end Stacks.Polytope.Sample
