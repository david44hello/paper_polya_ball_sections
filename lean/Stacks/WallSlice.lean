-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Stacks.SlabsCoordinates

@[expose] public noncomputable section

open Real Drum MeasureTheory Set Filter Topology Stacks.Slabs

namespace Stacks.WallCos

/-- The cross section at height `u` is empty outside `[-k,k]` and a closed
ball of the indicated radius inside, including the two endpoints. -/
private theorem mem_slice_iff {d : ℕ} (F : Chart d) {k : ℝ} (hk : 0 < k)
    (x : Euc d) (u : ℝ) :
    Slabs.join F (x,u) ∈ Metric.closedBall (0 : Euc (d+1)) k ↔
      u ∈ Icc (-k) k ∧ x ∈ Metric.closedBall (0 : Euc d) (k * √(1 - u^2/k^2)) := by
  have hu : u ∈ Icc (-k) k ↔ u^2 ≤ k^2 := by
    rw [sq_le_sq, abs_of_pos hk, abs_le, mem_Icc]
  have hr (h : u^2 ≤ k^2) : (k * √(1 - u^2/k^2))^2 = k^2 - u^2 := by
    rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr ((div_le_one (by positivity)).mpr h)),
      mul_sub, mul_one, mul_div_cancel₀ _ (pow_ne_zero 2 hk.ne')]
  rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) hk.le,
    join_norm_sq, hu, Metric.mem_closedBall, dist_zero_right,
    ← sq_le_sq₀ (norm_nonneg _) (by positivity)]
  constructor
  · intro h
    have h' := (le_add_of_nonneg_left (sq_nonneg ‖x‖)).trans h
    refine ⟨h', ?_⟩
    rw [hr h', le_sub_iff_add_le]
    exact h
  · rintro ⟨h,hx⟩
    rwa [hr h, le_sub_iff_add_le] at hx

/-- Integration of a height profile over the spectral ball in orthogonal coordinates. -/
theorem slice {d : ℕ} (hd : 1 ≤ d) (F : Chart d) {k : ℝ} (hk : 0 < k) {φ : ℝ → ℝ}
    (hc : Continuous φ) :
    (∫ ξ in Metric.closedBall (0 : Euc (d+1)) k, φ (height F ξ)) =
    unitBallVol d * k^d * ∫ u in Icc (-k) k, (Real.sqrt (1 - u^2/k^2))^d * φ u := by
  let : NeZero d := ⟨Nat.ne_of_gt hd⟩
  let B := Metric.closedBall (0 : Euc (d+1)) k
  let g := B.indicator (φ ∘ height F)
  have hh : Continuous (height F) :=
    ((WithLp.prod_continuous_ofLp 2 (Euc d) ℝ).comp F.symm.continuous).snd
  have hg : Integrable g :=
    ((hc.comp hh).continuousOn.integrableOn_compact (isCompact_closedBall _ _)).integrable_indicator
      measurableSet_closedBall
  have hp : MeasurePreserving (Slabs.join F) (volume.prod volume) volume := join_preserving F
  have he : MeasurableEmbedding (Slabs.join F) :=
    F.toHomeomorph.measurableEmbedding.comp (MeasurableEquiv.toLp 2 (Euc d × ℝ)).measurableEmbedding
  change (∫ ξ in B, (φ ∘ height F) ξ) = _
  rw [← integral_indicator measurableSet_closedBall, ← hp.integral_comp he g,
    integral_prod_symm (fun p => g (Slabs.join F p)) (hp.integrable_comp_of_integrable hg),
    ← integral_const_mul, ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  change (∫ x, g (Slabs.join F (x,u))) = _
  by_cases hu : u ∈ Icc (-k) k
  · rw [indicator_of_mem hu]
    let r := k * √(1 - u^2/k^2)
    have hsec : (fun x : Euc d => g (Slabs.join F (x,u))) =
        (Metric.closedBall (0 : Euc d) r).indicator (fun _ => φ u) := by
      funext x
      simp [g, B, Set.indicator, mem_slice_iff F hk, hu, r]
    have hr : 0 ≤ r := mul_nonneg hk.le (Real.sqrt_nonneg _)
    rw [hsec, integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul,
      Measure.addHaar_real_closedBall volume _ hr, finrank_euclideanSpace_fin]
    change r^d * unitBallVol d * φ u = _
    unfold r
    rw [mul_pow]
    ac_rfl
  · rw [indicator_of_notMem hu]
    apply integral_eq_zero_of_ae
    refine ae_of_all _ fun x => ?_
    exact indicator_of_notMem (fun h => hu ((mem_slice_iff F hk x u).mp h).1) _

end Stacks.WallCos
