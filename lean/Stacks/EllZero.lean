-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.Core
public import Drum.Analysis

@[expose] public noncomputable section

open Real Drum MeasureTheory Set Filter Topology

namespace Stacks.Billiard

/-- A line through a witness meets the level set at isolated parameters
inside the ball. The direction need not itself lie in the ball. -/
private theorem null_equal_line {d : ℕ} {f : Euc d → Euc d} {v w : Euc d}
    (hf : AnalyticOnNhd ℝ f (Metric.ball 0 1))
    (hw : w ∈ Metric.ball (0 : Euc d) 1) (hne : f w ≠ v) (y : Euc d) :
    ∀ᵐ t : ℝ ∂volume, t • y + w ∈ Metric.ball (0 : Euc d) 1 → f (t • y + w) ≠ v := by
  let r : ℝ → Euc d := fun t => t • y + w
  let U := r ⁻¹' Metric.ball 0 1
  have hU : MeasurableSet U :=
    measurableSet_ball.preimage (show Measurable r by unfold r; fun_prop)
  have hc : Convex ℝ U := by
    have hr : r = ⇑(AffineMap.lineMap (k := ℝ) w (y + w)) := by
      funext t
      simp [r, AffineMap.lineMap_apply_module']
    unfold U
    rw [hr]
    exact (convex_ball _ _).affine_preimage _
  have ha : AnalyticOnNhd ℝ (fun t => f (r t)) U := by
    intro t ht
    have hr : AnalyticAt ℝ r t := (analyticAt_id.smul analyticAt_const).add analyticAt_const
    exact (hf (r t) ht).comp hr
  have h0 : (0 : ℝ) ∈ U := by simpa [U, r] using hw
  apply (ae_restrict_iff' hU).mp
  apply Eventually.filter_mono (ae_restrict_le_codiscreteWithin hU)
  refine (ha.eqOn_or_eventually_ne_of_preconnected
    (analyticOnNhd_const (v := v)) hc.isPreconnected).resolve_left ?_
  intro he
  exact hne (by simpa [r] using he h0)

/-- If an analytic map differs from `v` somewhere in the open unit ball,
then its level set at `v` has volume zero in the ball. -/
theorem null_equal {d : ℕ} {f : Euc d → Euc d} {v : Euc d}
    (hf : AnalyticOnNhd ℝ f (Metric.ball 0 1))
    (hne : ∃ x ∈ Metric.ball (0 : Euc d) 1, f x ≠ v) :
    ∀ᵐ x : Euc d ∂volume, x ∈ Metric.ball (0 : Euc d) 1 → f x ≠ v := by
  obtain ⟨w, hw, hwv⟩ := hne
  let P (x : Euc d) := x ∈ Metric.ball (0 : Euc d) 1 → f x ≠ v
  have hP : MeasurableSet {x | P x} := by
    have ho : IsOpen {x | x ∈ Metric.ball (0 : Euc d) 1 ∧ f x ≠ v} := by
      refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
      exact inter_mem (Metric.isOpen_ball.mem_nhds hx.1)
        ((hf x hx.1).continuousAt (isOpen_compl_singleton.mem_nhds hx.2))
    rw [show {x | P x} = (Metric.ball (0 : Euc d) 1)ᶜ ∪
        {x | x ∈ Metric.ball (0 : Euc d) 1 ∧ f x ≠ v} by
      ext x
      simp only [P, mem_ofPred, mem_union, mem_compl_iff]
      tauto]
    exact measurableSet_ball.compl.union ho.measurableSet
  -- Fubini gives a single nonzero scale that works for almost every direction.
  have ht : ∀ᵐ t : ℝ ∂volume, ∀ᵐ y : Euc d ∂volume, P (t • y + w) := by
    have hm : MeasurableSet {z : Euc d × ℝ | P (z.2 • z.1 + w)} :=
      hP.preimage (show Measurable (fun z : Euc d × ℝ => z.2 • z.1 + w) by fun_prop)
    exact (Measure.ae_ae_comm (p := fun y t => P (t • y + w)) hm).mp
      (ae_of_all _ (null_equal_line hf hw hwv))
  have hn : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by simp [ae_iff]
  obtain ⟨t, ht0, hy⟩ := (hn.and ht).exists
  -- Pull the conclusion back by the inverse affine map.
  have hs := (Measure.quasiMeasurePreserving_smul volume (inv_ne_zero ht0)).ae hy
  have hx := (measurePreserving_sub_right volume w).quasiMeasurePreserving.ae hs
  simpa only [smul_inv_smul₀ ht0, sub_add_cancel] using hx

end Stacks.Billiard
