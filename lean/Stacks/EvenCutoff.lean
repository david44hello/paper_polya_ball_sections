-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.EvenLimit

@[expose] public section

noncomputable section

namespace Stacks.Even

open MeasureTheory Set Filter Polynomial
open scoped Topology Real ContDiff

/-! ### Passage from smooth tests to the arcsine weight -/

variable {R r : ℝ} {w b : ℝ → ℝ}

/-- A smooth cutoff equal to one on the inner closed interval. -/
def cutoff (R r : ℝ) : ℝ → ℝ :=
  if h : r ∈ Ioo 0 R then
    (⟨r, (r + R) / 2, h.1, by linarith [h.2]⟩ : ContDiffBump (0 : ℝ)).toFun
  else 0

theorem cutoff_test (hr : r ∈ Ioo 0 R) : Test R (cutoff R r) := by
  let χ : ContDiffBump (0 : ℝ) := ⟨r, (r + R) / 2, hr.1, by linarith [hr.2]⟩
  rw [cutoff, dite_eq_left hr]
  refine ⟨χ.contDiff, ?_⟩
  change tsupport χ ⊆ _
  rw [χ.tsupport_eq]
  intro x hx
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hx
  change |x| ≤ (r + R) / 2 at hx
  exact abs_lt.mp (hx.trans_lt (by linarith [hr.2]))

theorem cutoff_bounds (hr : r ∈ Ioo 0 R) (x : ℝ) : cutoff R r x ∈ Icc (0 : ℝ) 1 := by
  let χ : ContDiffBump (0 : ℝ) := ⟨r, (r + R) / 2, hr.1, by linarith [hr.2]⟩
  rw [cutoff, dite_eq_left hr]
  exact ⟨χ.nonneg, χ.le_one⟩

theorem cutoff_eventually {x : ℝ} (hx : x ∈ Ioo (-R) R) :
    ∀ᶠ r in 𝓝[<] R, cutoff R r x = 1 := by
  filter_upwards [Ioo_mem_nhdsLT (abs_lt.mpr hx)] with r hr
  have ht : r ∈ Ioo 0 R := ⟨(abs_nonneg x).trans_lt hr.1, hr.2⟩
  let χ : ContDiffBump (0 : ℝ) := ⟨r, (r + R) / 2, ht.1, by linarith [ht.2]⟩
  rw [cutoff, dite_eq_left ht]
  apply χ.one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
  exact hr.1.le

theorem cutoff_mul_test (hr : r ∈ Ioo 0 R)
    (hw : ∀ x ∈ Ioo (-R) R, ContDiffAt ℝ ∞ w x) : Test R (cutoff R r * w) := by
  have ht := cutoff_test hr
  refine ⟨contDiff_iff_contDiffAt.mpr fun x => ?_, tsupport_mul_subset_left.trans ht.2⟩
  by_cases hx : x ∈ Ioo (-R) R
  · exact ht.1.contDiffAt.mul (hw x hx)
  have hs : x ∉ tsupport (cutoff R r) := fun h => hx (ht.2 h)
  refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
  filter_upwards [(isClosed_tsupport (cutoff R r)).isOpen_compl.mem_nhds hs] with y hy
  rw [Pi.mul_apply, image_eq_zero_of_notMem_tsupport hy, zero_mul]

theorem smooth_weighted_monomial (j : ℕ) :
    ∀ x ∈ Ioo (-R) R, ContDiffAt ℝ ∞ (fun t => t ^ j * arcsine R t) x := by
  intro x hx
  have hp : 0 < R ^ 2 - x ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hx.2) (sub_pos.mpr hx.1)]
  have hs : ContDiffAt ℝ ∞ (fun t => R ^ 2 - t ^ 2) x := by fun_prop
  exact (contDiffAt_id.pow j).mul
    (contDiffAt_const.div (hs.sqrt hp.ne') (Real.sqrt_pos.mpr hp).ne')

/-- The lost part of the test tends to zero in L^(4/3). -/
theorem cutoff_error (hR : 0 < R) (hw : MemLp w (ENNReal.ofReal (4 / 3))
    (volume.restrict (Ioo (-R) R))) :
    Tendsto (fun r => ∫ x in Ioo (-R) R, ‖(w - cutoff R r * w) x‖ ^ (4 / 3 : ℝ))
      (𝓝[<] R) (𝓝 0) := by
  have hi := hw.integrable_norm_rpow (by positivity) ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal (by norm_num)] at hi
  have hz : (∫ _ : ℝ in Ioo (-R) R, (0 : ℝ)) = 0 := by simp
  rw [← hz]
  apply tendsto_integral_filter_of_dominated_convergence _ _ _ hi
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [cutoff_eventually hx] with r hr
    simp [hr, Real.zero_rpow (by norm_num : (4 / 3 : ℝ) ≠ 0)]
  · filter_upwards [Ioo_mem_nhdsLT hR] with r hr
    have hc := (cutoff_test hr).1.continuous.aestronglyMeasurable
      (μ := volume.restrict (Ioo (-R) R))
    have hm := hw.aestronglyMeasurable
    exact ((hm.sub (hc.mul hm)).norm.aemeasurable.pow_const _).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsLT hR] with r hr
    refine .of_forall fun x => ?_
    rw [Real.norm_eq_abs (_ ^ (_ : ℝ)), abs_of_nonneg (by positivity)]
    apply Real.rpow_le_rpow (norm_nonneg _) _ (by norm_num)
    rw [Pi.sub_apply, Pi.mul_apply, ← one_sub_mul, norm_mul, Real.norm_eq_abs]
    obtain ⟨hl, hu⟩ := cutoff_bounds hr x
    exact mul_le_of_le_one_left (norm_nonneg _) (by rw [abs_of_nonneg (by linarith)]; linarith)

theorem cutoff_pairing (hR : 0 < R) {g : ℝ → ℝ}
    (hi : IntegrableOn (fun x => g x * w x) (Ioo (-R) R)) :
    Tendsto (fun r => ∫ x in Ioo (-R) R, g x * (cutoff R r * w) x)
      (𝓝[<] R) (𝓝 (∫ x in Ioo (-R) R, g x * w x)) := by
  have he (r x : ℝ) : g x * (cutoff R r * w) x = cutoff R r x * (g x * w x) := by
    rw [Pi.mul_apply, mul_left_comm]
  simp only [he]
  apply tendsto_integral_filter_of_dominated_convergence _ _ _ hi.norm
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [cutoff_eventually hx] with r hr
    simp [hr]
  · filter_upwards [Ioo_mem_nhdsLT hR] with r hr
    exact (cutoff_test hr).1.continuous.aestronglyMeasurable.mul hi.aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsLT hR] with r hr
    refine .of_forall fun x => ?_
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (cutoff_bounds hr x).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (cutoff_bounds hr x).2

/-- Transfer a known pairing limit from the regularisations to the representative
of the weak transform. Approximate the test in L^(4/3) from inside the interval. -/
theorem limit_eq_pairing (hR : 0 < R) (hs : Supported R b) (hb : MemLp b 4 volume)
    {c : ℝ} {p : ℝ[X]} (hh : ∀ φ, Test R φ → hilbertAction b φ = action (profile c p) φ)
    (hw : MemLp w (ENNReal.ofReal (4 / 3)) (volume.restrict (Ioo (-R) R)))
    (hc : ∀ x ∈ Ioo (-R) R, ContDiffAt ℝ ∞ w x) {L : ℝ}
    (ht : Tendsto (fun ε => ∫ x in Ioo (-R) R, regularized R b ε x * w x)
      (𝓝[>] 0) (𝓝 L)) :
    L = ∫ x in Ioo (-R) R, profile c p x * w x := by
  have := holder_four
  have hb' := hb.restrict (Ioo (-R) R)
  have hi : IntegrableOn b (Ioo (-R) R) := hb'.integrable (by norm_num)
  have hw' : IntegrableOn w (Ioo (-R) R) :=
    hw.integrable (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num))
  have hg := integrable_mul_on_interval hw' (continuous_profile c p).continuousOn
  obtain ⟨M, hM⟩ := uniform_pairing_bound hR hb'
  have hu := ((cutoff_error hR hw).rpow_const_nhds_zero
    (by norm_num : (0 : ℝ) < 1 / (4 / 3))).const_mul M
  rw [mul_zero] at hu
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  refine le_of_tendsto_of_tendsto ((cutoff_pairing hR hg).const_sub L).norm hu ?_
  filter_upwards [Ioo_mem_nhdsLT hR] with r hr
  have hφ := cutoff_mul_test hr hc
  have hφ' : MemLp (cutoff R r * w) (ENNReal.ofReal (4 / 3)) (volume.restrict (Ioo (-R) R)) :=
    hφ.1.continuous.memLp_of_hasCompactSupport hφ.compact
  have hv := pairing_limit_on_tests hs (hb.locallyIntegrable (by norm_num)) hh hφ
  refine le_of_tendsto (ht.sub hv).norm ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε hε
  have hreg := regularized_memLp hi hε.1
  have h₁ : IntegrableOn (fun x => regularized R b ε x * w x) (Ioo (-R) R) :=
    hreg.integrable_mul hw
  have h₂ := regularized_mul_test hφ hi hε.1
  rw [← integral_sub h₁ h₂]
  simpa only [Pi.sub_apply, mul_sub] using hM ε hε _ (hw.sub hφ')

/-- The complete arcsine moment identity for a representative known only by
distributional testing. This route does not assume convergence in L⁴. -/
theorem moment_identity_of_tests (hR : 0 < R) (hs : Supported R b) (hb : MemLp b 4 volume)
    {c : ℝ} {p : ℝ[X]} (hh : ∀ φ, Test R φ → hilbertAction b φ = action (profile c p) φ) :
    MomentIdentity R (profile c p) b := by
  have := holder_four
  have hb' := hb.restrict (Ioo (-R) R)
  have hi : IntegrableOn b (Ioo (-R) R) := hb'.integrable (by norm_num)
  have ha : IntegrableOn (fun x => b x * arcsine R x) (Ioo (-R) R) :=
    hb'.integrable_mul (arcsine_memLp hR)
  intro j
  rw [← weighted_pairing]
  symm
  apply limit_eq_pairing hR hs hb hh (weighted_monomial_memLp hR j) (smooth_weighted_monomial j)
  simp only [weighted_pairing]
  exact pairing_tendsto hR hi ha j

end Stacks.Even
end
