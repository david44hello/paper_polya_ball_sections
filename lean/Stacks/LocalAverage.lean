-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.LocalBounds

@[expose] public noncomputable section
open Drum MeasureTheory Set Filter Topology Metric
open scoped ENNReal ContDiff
namespace Stacks.LocalCount

variable {d : ℕ} {U : Set (Euc d)} {k r : ℝ} {S : Patch.Spectrum U k}

theorem approximation (x : Euc d) (hr : 0 < r)
    (hu : closedBall x (2*r) ⊆ U) :
    ∃ u : ℕ → Euc d → ℝ, (∀ n, u n ∈ testFunctions U) ∧
      (∀ n z, 0 ≤ u n z) ∧ ∀ g : Euc d → ℝ, Integrable g →
        Tendsto (fun n => l2Inner g (u n)) atTop (𝓝 (∫ z in closedBall x r, g z)) := by
  let b : ℕ → ContDiffBump x := fun n =>
    ⟨r,r + r * Bounded.margin n,hr,lt_add_of_pos_right _ (mul_pos hr (Bounded.margin_pos n))⟩
  refine ⟨fun n => b n,fun n => ⟨(b n).contDiff,(b n).hasCompactSupport,?_⟩,
    fun n _ => (b n).nonneg,fun g hg => ?_⟩
  · rw [(b n).tsupport_eq]
    have ha : Bounded.margin n ≤ 1 := by
      unfold Bounded.margin
      rw [div_le_iff₀ (by positivity),one_mul]
      simp
    refine (closedBall_subset_closedBall ?_).trans hu
    change r + r * Bounded.margin n ≤ _
    linarith [mul_le_of_le_one_right hr.le ha]
  rw [← integral_indicator measurableSet_closedBall]
  unfold l2Inner
  refine tendsto_integral_of_dominated_convergence (fun z => ‖g z‖)
    (fun n => hg.aestronglyMeasurable.mul (b n).continuous.aestronglyMeasurable)
    hg.norm (fun n => Eventually.of_forall fun z => ?_) (Eventually.of_forall fun z => ?_)
  · rw [norm_mul,Real.norm_of_nonneg (b n).nonneg]
    exact mul_le_of_le_one_right (norm_nonneg _) (b n).le_one
  by_cases hz : z ∈ closedBall x r
  · rw [indicator_of_mem hz]
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun n => by
      change g z = g z * b n z
      rw [(b n).one_of_mem_closedBall hz,mul_one])
  rw [indicator_of_notMem hz]
  have hl : Tendsto (fun n => (b n).rOut) atTop (𝓝 r) := by
    simpa [b] using (Bounded.margin_zero.const_mul r).const_add r
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hl.eventually_lt_const (lt_of_not_ge (mt mem_closedBall.mpr hz))] with n hn
  rw [(b n).zero_of_le_dist hn.le,mul_zero]

theorem mode_integrable (S : Patch.Spectrum U k) (i : ℕ) : Integrable (S.φ i) := by
  have hs : Function.support (S.φ i) ⊆ U := fun x hx => by
    by_contra hn
    exact hx (S.basis.off i x hn)
  have : IsFiniteMeasure (volume.restrict U) := ⟨by simpa using S.domain.2.2⟩
  exact (integrableOn_iff_integrable_of_support_subset hs).mp
    (((S.basis.rep i).lp.restrict _).integrable (by norm_num))

theorem average_le (hs : Step S) (hk : 0 < k) (x : Euc d) (hr : 0 < r)
    (hu : closedBall x (2*r) ⊆ U) :
    (∑ j ∈ S.active, (⨍ z in closedBall x r, S.φ j z)^2) ≤ constant d * k^d := by
  obtain ⟨u,ht,hp,h⟩ := approximation x hr hu
  have hv : Tendsto (fun n => oneNorm (u n)) atTop (𝓝 (volume.real (closedBall x r))) := by
    have hi : Integrable (U.indicator (fun _ => (1:ℝ))) :=
      (integrable_indicator_iff S.domain.1.measurableSet).mpr (integrableOn_const S.domain.2.2.ne)
    have hc := h _ hi
    have he : (∫ z in closedBall x r, U.indicator (fun _ => (1:ℝ)) z) =
        volume.real (closedBall x r) := by
      rw [setIntegral_indicator S.domain.1.measurableSet,inter_eq_left.mpr
        ((closedBall_subset_closedBall (show r ≤ 2*r by linarith)).trans hu),setIntegral_const,
        smul_eq_mul,mul_one]
    rw [he] at hc
    refine hc.congr' (Eventually.of_forall fun n => ?_)
    apply integral_congr_ae
    refine Eventually.of_forall fun z => ?_
    change U.indicator (fun _ => (1:ℝ)) z * u n z = |u n z|
    rw [abs_of_nonneg (hp n z)]
    by_cases hz : z ∈ U
    · rw [indicator_of_mem hz,one_mul]
    · rw [indicator_of_notMem hz,zero_mul]
      exact (image_eq_zero_of_notMem_tsupport (fun h => hz ((ht n).2.2 h))).symm
  have hq := tendsto_finsetSum S.active fun j _ => ((h _ (mode_integrable S j)).pow 2)
  have he := le_of_tendsto_of_tendsto' hq ((hv.pow 2).const_mul (constant d * k^d))
    (fun n => estimate hs hk (ht n))
  have hm : 0 < volume.real (closedBall x r) :=
    ENNReal.toReal_pos (measure_closedBall_pos volume x hr).ne' isBounded_closedBall.measure_lt_top.ne
  simp_rw [setAverage_eq,smul_eq_mul,mul_pow,← Finset.mul_sum,inv_pow]
  exact (inv_mul_le_iff₀ (sq_pos_of_pos hm)).mpr (he.trans_eq (mul_comm _ _))

theorem density_le (hs : Step S) (hk : 0 < k) :
    ∀ᵐ z, S.ρ z ≤ constant d * k^d := by
  have hav (j) : ∀ᵐ z, Tendsto (fun r : ℝ => ⨍ y in closedBall z r, S.φ j y)
      (𝓝[>] 0) (𝓝 (S.φ j z)) := by
    filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average volume
      (mode_integrable S j).locallyIntegrable 1] with z hz
    exact hz (fun _ => z) (fun r => r) tendsto_id (by
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact mem_closedBall_self (mul_nonneg zero_le_one (show 0 < r from hr).le))
  filter_upwards [ae_all_iff.mpr hav] with z hz
  by_cases hu : z ∈ U
  · obtain ⟨δ,hδ,hin⟩ := Metric.isOpen_iff.mp S.domain.1 _ hu
    refine le_of_tendsto (tendsto_finsetSum S.active fun i _ => (hz i).pow 2) ?_
    filter_upwards [Ioo_mem_nhdsGT (half_pos hδ)] with r hr
    exact average_le hs hk _ hr.1 ((closedBall_subset_ball (by linarith [hr.2])).trans hin)
  rw [S.off z hu]
  exact (mul_pos (constant_pos _) (pow_pos hk _)).le

end Stacks.LocalCount
