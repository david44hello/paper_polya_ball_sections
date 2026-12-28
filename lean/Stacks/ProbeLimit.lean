-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.ModeAverage
public import Stacks.ModeTrace
public import Drum.Analysis

@[expose] public noncomputable section
open Drum MeasureTheory Set Filter Topology Metric

namespace Stacks.Patch.Spectrum

variable {d : ℕ} {U : Set (Euc d)} {k r s : ℝ} {x : Euc d}

private def probeBump (x : Euc d) (hs : 0 < s) (n : ℕ) : ContDiffBump x :=
  ⟨s, s + s * Bounded.margin n, hs, lt_add_of_pos_right _ (mul_pos hs (Bounded.margin_pos n))⟩

private theorem probeBump_support (x : Euc d) (hs : 0 < s) (n : ℕ) :
    tsupport (probeBump x hs n) ⊆ closedBall x (2*s) := by
  rw [(probeBump x hs n).tsupport_eq]
  have hm : Bounded.margin n ≤ 1 := by
    unfold Bounded.margin
    rw [div_le_iff₀ (by positivity), one_mul]
    simp
  apply closedBall_subset_closedBall
  change s + s * Bounded.margin n ≤ 2*s
  linarith [mul_le_of_le_one_right hs.le hm]

-- The inner radius stays fixed, so the limit includes every boundary point.
private theorem probeBump_eventually (x : Euc d) (hs : 0 < s) (z : Euc d) :
    ∀ᶠ n in atTop, probeBump x hs n z = (closedBall x s).indicator (fun _ => (1 : ℝ)) z := by
  by_cases hz : z ∈ closedBall x s
  · rw [indicator_of_mem hz]
    exact .of_forall fun n => (probeBump x hs n).one_of_mem_closedBall hz
  rw [indicator_of_notMem hz]
  have hl : Tendsto (fun n => (probeBump x hs n).rOut) atTop (𝓝 s) := by
    simpa [probeBump] using (Bounded.margin_zero.const_mul s).const_add s
  filter_upwards [hl.eventually_lt_const (lt_of_not_ge (mt mem_closedBall.mpr hz))] with n hn
  exact (probeBump x hs n).zero_of_le_dist hn.le

private theorem probeBump_inner (x : Euc d) (hs : 0 < s) {g : Euc d → ℝ} (hg : Integrable g) :
    Tendsto (fun n => l2Inner g (probeBump x hs n)) atTop
      (𝓝 (∫ z in closedBall x s, g z)) := by
  rw [← integral_indicator measurableSet_closedBall]
  unfold l2Inner
  refine tendsto_integral_of_dominated_convergence (fun z => ‖g z‖)
    (fun n => hg.aestronglyMeasurable.mul (probeBump x hs n).continuous.aestronglyMeasurable)
    hg.norm (fun n => .of_forall fun z => ?_) (.of_forall fun z => ?_)
  · rw [norm_mul, Real.norm_of_nonneg (probeBump x hs n).nonneg]
    exact mul_le_of_le_one_right (norm_nonneg _) (probeBump x hs n).le_one
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [probeBump_eventually x hs z] with n hn
  rw [hn]
  by_cases hz : z ∈ closedBall x s <;> simp [hz]

private theorem probeBump_test (hs : 0 < s) (hu : closedBall x (2*s) ⊆ U) (n : ℕ) :
    ⇑(probeBump x hs n) ∈ testFunctions U :=
  ⟨(probeBump x hs n).contDiff, (probeBump x hs n).hasCompactSupport,
    (probeBump_support x hs n).trans hu⟩

private theorem probeBump_off (hs : 0 < s) (n : ℕ) {z : Euc d} (hz : z ∉ closedBall x (2*s)) :
    probeBump x hs n z = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hz (probeBump_support x hs n h)

private theorem probeBump_mass (x : Euc d) (hs : 0 < s) (n : ℕ) :
    Drum.mass (probeBump x hs n) ≤ volume.real (closedBall x (2*s)) := by
  rw [Drum.mass, ← integral_indicator_one measurableSet_closedBall]
  refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    ((integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const isBounded_closedBall.measure_lt_top.ne)) (.of_forall fun z => ?_)
  by_cases hz : z ∈ closedBall x (2*s)
  · rw [indicator_of_mem hz]
    exact pow_le_one₀ (probeBump x hs n).nonneg (probeBump x hs n).le_one
  simp [hz, probeBump_off hs n hz]

-- Parseval controls each mode by the same mass bound for every bump.
private theorem probeBump_series (S : Spectrum U k) {f : ℝ → ℝ} (hf : tail_sum U r f)
    (hs : 0 < s) (hu : closedBall x (2*s) ⊆ U) :
    Tendsto (fun n => ∑' j : ℕ, f (r * root U j) * l2Inner (S.φ j) (probeBump x hs n) ^ 2)
      atTop (𝓝 (∑' j : ℕ, f (r * root U j) * (∫ z in closedBall x s, S.φ j z) ^ 2)) := by
  unfold tail_sum at hf
  have ha : Summable (fun j => |f (r * root U j)|) := by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun j => ?_) hf
    exact le_mul_of_one_le_right (abs_nonneg _)
      (one_le_pow₀ (le_add_of_nonneg_right (Real.sqrt_nonneg _)))
  refine tendsto_tsum_of_dominated_convergence (ha.mul_right (volume.real (closedBall x (2*s))))
    (fun j => ((probeBump_inner x hs (LocalCount.mode_integrable S j)).pow 2).const_mul _)
    (.of_forall fun n j => ?_)
  have hp := ((S.basis.expansion S.dim S.domain).2 _ (probeBump_test hs hu n)).1
  have hj := sum_le_hasSum ({j} : Finset ℕ) (fun _ _ => sq_nonneg _) hp
  rw [Finset.sum_singleton] at hj
  rw [Real.norm_eq_abs, abs_mul, abs_pow, sq_abs]
  exact mul_le_mul_of_nonneg_left (hj.trans (probeBump_mass x hs n)) (abs_nonneg _)

private theorem probe_prod_ball (x : Euc d) (s : ℝ) :
    closedBall (x,x) s = closedBall x s ×ˢ closedBall x s := by
  ext p
  simp only [mem_closedBall, Prod.dist_eq, max_le_iff, mem_prod]

private theorem probeBump_kernel (x : Euc d) (hs : 0 < s)
    {K : Euc d × Euc d → ℝ} (hc : Continuous K) :
    Tendsto (fun n => ∫ p : Euc d × Euc d, probeBump x hs n p.1 * probeBump x hs n p.2 * K p)
      atTop (𝓝 (∫ p in closedBall (x,x) s, K p)) := by
  rw [← integral_indicator measurableSet_closedBall]
  have hi : Integrable ((closedBall (x,x) (2*s)).indicator (fun p => ‖K p‖)) :=
    (hc.norm.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).integrable_indicator
      measurableSet_closedBall
  refine tendsto_integral_of_dominated_convergence _ (fun n => ?_) hi
    (fun n => .of_forall fun p => ?_) (.of_forall fun p => ?_)
  · have hb := (probeBump x hs n).continuous
    exact (((hb.comp continuous_fst).mul (hb.comp continuous_snd)).mul hc).aestronglyMeasurable
  · by_cases hp : p ∈ closedBall (x,x) (2*s)
    · rw [indicator_of_mem hp, norm_mul, norm_mul,
        Real.norm_of_nonneg (probeBump x hs n).nonneg,
        Real.norm_of_nonneg (probeBump x hs n).nonneg]
      exact mul_le_of_le_one_left (norm_nonneg _)
        ((mul_le_of_le_one_right (probeBump x hs n).nonneg (probeBump x hs n).le_one).trans
          (probeBump x hs n).le_one)
    rw [indicator_of_notMem hp]
    rw [probe_prod_ball, mem_prod] at hp
    rcases not_and_or.mp hp with h₁ | h₂
    · simp [probeBump_off hs n h₁]
    · simp [probeBump_off hs n h₂]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [probeBump_eventually x hs p.1, probeBump_eventually x hs p.2] with n h₁ h₂
  rw [h₁, h₂, probe_prod_ball]
  by_cases hp : p.1 ∈ closedBall x s <;> by_cases hq : p.2 ∈ closedBall x s <;>
    simp [hp, hq]

/-- The quadratic identity on smooth tests extends to the normalized closed-ball probe. -/
theorem ball_probe {d : ℕ} {U : Set (Euc d)} {k r s : ℝ} (S : Spectrum U k)
    {f : ℝ → ℝ} (hf : tail_sum U r f) {K : Euc d × Euc d → ℝ} (hc : Continuous K)
    {x : Euc d} (hs : 0 < s) (hu : closedBall x (2*s) ⊆ U)
    (h : ∀ v ∈ testFunctions U, tsupport v ⊆ closedBall x (2*s) →
      (∑' j : ℕ, f (r * Real.sqrt (dirichletEig0 U j)) * (l2Inner (S.φ j) v)^2) =
        ∫ p : Euc d × Euc d, v p.1 * v p.2 * K p) :
    S.probe r f x s = ⨍ p in closedBall (x,x) s, K p := by
  have he := tendsto_nhds_unique_of_eventuallyEq (probeBump_series S hf hs hu)
    (probeBump_kernel x hs hc) (.of_forall fun n =>
      h _ (probeBump_test hs hu n) (probeBump_support x hs n))
  have hvol : volume.real (closedBall (x,x) s) = volume.real (closedBall x s) ^ 2 := by
    rw [probe_prod_ball, measureReal_def, Measure.volume_eq_prod, Measure.prod_prod,
      ENNReal.toReal_mul, measureReal_def, sq]
  rw [probe, setAverage_eq, smul_eq_mul, hvol, ← he, ← tsum_mul_left]
  refine tsum_congr fun j => ?_
  rw [setAverage_eq, smul_eq_mul, mul_pow, inv_pow, mul_left_comm]

end Stacks.Patch.Spectrum
