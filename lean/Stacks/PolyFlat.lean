-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PolyTube

@[expose] public noncomputable section

open Drum Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace

namespace Stacks.Polytope
variable {d M : ℕ} {P : Body d M} {R k : ℝ} {W : Planes d M}

theorem eval_bound (hW : ‖W‖ ≤ 1) (i : Fin M) (x y : Euc d) :
    ⟪W i,x⟫ - ⟪W i,y⟫ ≤ dist x y := by
  rw [← inner_sub_right,dist_eq_norm]
  exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_left
    (norm_nonneg _) ((pi_norm_le_iff_of_nonneg zero_le_one).mp hW i)))

/-- If a different inequality is violated while the maximizing inequality
at the center is satisfied, a pair of planes intersects nearby. -/
theorem intersection_near (hW : ‖W‖ ≤ 1) {c z : Euc d} (hc : c ∈ closure (cell W))
    (hr : ‖c‖ ≤ R) {i j : Fin M} (hi : ⟪W j,c⟫ ≤ ⟪W i,c⟫)
    (hz : ⟪W i,z⟫ < 1) (hj : 1 ≤ ⟪W j,z⟫) (hd : dist c z ≤ 1/2) :
    ∃ w ∈ crossings W, dist c w ≤ (2*R+3) * dist c z := by
  have hne : W i ≠ W j := fun h => (by rw [h] at hz; exact hz.not_ge hj)
  have hf (l : Fin M) : Continuous (fun x => ⟪W l,x⟫) := continuous_const.inner continuous_id
  obtain ⟨u,hu,he⟩ := (convex_segment (𝕜 := ℝ) c z).isPreconnected.intermediate_value₂
    (left_mem_segment _ _ _) (right_mem_segment _ _ _) (hf j).continuousOn (hf i).continuousOn
    hi (hz.le.trans hj)
  have h₁ : dist u c ≤ dist c z :=
    (Metric.mem_closedBall.mp ((convex_closedBall c (dist c z)).segment_subset
      (Metric.mem_closedBall_self dist_nonneg) (Metric.mem_closedBall.mpr (dist_comm z c).le) hu))
  have h₂ : dist z u ≤ dist c z := by
    rw [dist_comm]
    exact Metric.mem_closedBall.mp ((convex_closedBall z (dist c z)).segment_subset
      (Metric.mem_closedBall.mpr le_rfl) (Metric.mem_closedBall_self dist_nonneg) hu)
  let a := ⟪W i,u⟫
  have hp : 1 - dist c z ≤ a := by
    unfold a
    linarith [eval_bound hW j z u]
  have hq : a ≤ 1 + dist c z := by
    unfold a
    linarith [(cell_closure W c).mp hc i, eval_bound hW i u c]
  have ha : 0 < a := by linarith
  have hn : ‖u‖ ≤ R+1 := by
    rw [dist_eq_norm] at h₁
    linarith [norm_sub_norm_le u c]
  have hl : |a⁻¹ - 1| ≤ 2 * dist c z := by
    rw [inv_eq_one_div,div_sub_one ha.ne',abs_div,abs_of_pos ha,div_le_iff₀ ha]
    refine (abs_le.mpr ⟨by linarith,by linarith⟩ : |1-a| ≤ dist c z).trans ?_
    nlinarith [dist_nonneg (x := c) (y := z)]
  refine ⟨a⁻¹ • u,⟨i,j,hne,?_,?_⟩,?_⟩
  · rw [real_inner_smul_right]; exact inv_mul_cancel₀ ha.ne'
  · rw [real_inner_smul_right,he]; exact inv_mul_cancel₀ ha.ne'
  refine (dist_triangle _ u _).trans ?_
  rw [dist_comm c u,dist_comm u (a⁻¹ • u),dist_eq_norm (a⁻¹ • u),
    show a⁻¹ • u - u = (a⁻¹ - 1) • u by rw [sub_smul,one_smul],norm_smul,Real.norm_eq_abs]
  linarith [mul_le_mul hl hn (norm_nonneg _) (by positivity)]

namespace Position
variable (H : Position P k R)

theorem origin_closure {u : Euc d} (hu : u ∈ closure P.region) :
    H.origin u ∈ closure (cell H.walls) := by
  have hc : Continuous H.origin := H.x.A.symm.continuous.comp (continuous_id.sub continuous_const)
  rw [← H.walls_eq]
  exact closure_minimal (s := P.region) (t := H.origin ⁻¹' closure H.x.U)
    (fun _ hx => subset_closure (H.origin_mem hx)) (isClosed_closure.preimage hc) hu

/-- On the entire window the domain is cut out by one of the original
inequalities. There is no lower bound on any angle. -/
theorem flat {u : Euc d} (hu : u ∈ closure P.region) {r : ℝ}
    (hr : r ≤ H.x.short/2) (hd : (2*R+3)*r ≤ Metric.infDist (H.back u) H.edges) :
    ∃ i : Fin M, ∀ v ∈ Metric.ball u r, v ∈ P.region ↔ ⟪H.walls i,H.origin v⟫ < 1 := by
  let _ : Nonempty (Fin M) := ⟨⟨0,P.npos.trans_le P.bound⟩⟩
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image (fun i => ⟪H.walls i,H.origin u⟫)
    Finset.univ_nonempty
  refine ⟨i,fun v hv => ⟨fun h => ?_,fun h => ?_⟩⟩
  · have h' := H.origin_mem h
    rw [H.walls_eq] at h'
    exact h' i
  have hp := H.x.short_pos
  have ht : H.x.short * dist (H.origin u) (H.origin v) < r := by
    rw [← H.back_dist]
    have h₁ := H.contraction.dist_le_mul u v
    rw [NNReal.coe_one, one_mul,dist_comm u v] at h₁
    exact h₁.trans_lt (Metric.mem_ball.mp hv)
  have hc : H.origin v ∈ cell H.walls := by
    intro j
    by_contra! hn
    obtain ⟨w,hw,hle⟩ := intersection_near H.walls_bound (H.origin_closure hu)
      (H.origin_norm hu) (hi j (Finset.mem_univ j)) h hn
      (le_of_mul_le_mul_left (by linarith) hp)
    have hb := Metric.infDist_le_dist_of_mem (x := H.back u)
      (show H.x.short • w ∈ H.edges from ⟨w,hw,rfl⟩)
    rw [back,dist_eq_norm,← smul_sub,norm_smul,Real.norm_of_nonneg hp.le,← dist_eq_norm] at hb
    have hR := H.large
    unfold back at hd
    linarith [mul_le_mul_of_nonneg_left hle hp.le,
      mul_lt_mul_of_pos_left ht (show 0 < 2*R+3 by linarith)]
  rw [← H.walls_eq] at hc
  exact H.returned v ▸ (show H.forward (H.origin v) ∈ P.region from (H.point _).mpr hc)

end Position
end Stacks.Polytope
