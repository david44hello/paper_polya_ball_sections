-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.EvenAbel

@[expose] public section

noncomputable section

namespace Stacks.Even

open MeasureTheory Set Filter Polynomial
open scoped Topology Real ContDiff

/-! ### Identification of the Abel limit with the symmetric principal value -/

variable {R ε : ℝ} {φ : ℝ → ℝ}

/-- Continuous extension of the symmetric difference quotient. -/
def symmetricSlope (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  dslope (fun t => φ t - φ (-t)) 0 x / 2

theorem symmetricSlope_apply (φ : ℝ → ℝ) {x : ℝ} (hx : x ≠ 0) :
    symmetricSlope φ x = (φ x - φ (-x)) / x / 2 := by
  simp [symmetricSlope, dslope_of_ne _ hx, slope_def_field]

theorem Test.slope_integrable (hφ : Test R φ) : Integrable (symmetricSlope φ) := by
  have hd := (contDiff_infty_iff_deriv.mp hφ.1).1
  have hg : Differentiable ℝ (fun t => φ t - φ (-t)) :=
    hd.sub (hd.comp differentiable_id.neg)
  have hc : Continuous (symmetricSlope φ) := by
    apply Continuous.div_const
    apply continuous_iff_continuousAt.mpr
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · exact continuousAt_dslope_same.mpr (hg 0)
    · exact (continuousAt_dslope_of_ne hx).mpr hg.continuous.continuousAt
  apply hc.integrable_of_hasCompactSupport
  apply exists_compact_iff_hasCompactSupport.mp
  refine ⟨Icc (-|R|) |R|, isCompact_Icc, ?_⟩
  intro x hx
  have hx0 : x ≠ 0 := fun he => hx (by simp [he, abs_nonneg])
  have h1 : φ x = 0 := by
    by_contra hn
    have hm := hφ.2 (subset_tsupport φ hn)
    exact hx ⟨by linarith [hm.1, le_abs_self R], by linarith [hm.2, le_abs_self R]⟩
  have h2 : φ (-x) = 0 := by
    by_contra hn
    have hm := hφ.2 (subset_tsupport φ hn)
    exact hx ⟨by linarith [hm.2, le_abs_self R], by linarith [hm.1, le_abs_self R]⟩
  simp [symmetricSlope_apply φ hx0, h1, h2]

theorem pair_odd {k : ℝ → ℝ} (hk : ∀ x, k (-x) = -k x)
    (hi : Integrable (fun x => φ x * k x)) :
    (∫ x, φ x * k x) = ∫ x, symmetricSlope φ x * (x * k x) := by
  have he (x : ℝ) : symmetricSlope φ x * (x * k x) =
      (φ x * k x + φ (-x) * k (-x)) / 2 := by
    by_cases hx : x = 0
    · have hz : k 0 = 0 := by have := hk 0; simp at this; linarith
      simp [hx, hz]
    rw [symmetricSlope_apply φ hx, hk]
    field_simp
    ring
  simp only [he]
  rw [integral_div, integral_add hi hi.comp_neg,
    integral_neg_eq_self (fun x => φ x * k x) volume]
  ring

theorem abel_slope (hφ : Test R φ) :
    Tendsto (fun ε => ∫ x, φ x * oddKernel ε x) (𝓝[>] 0) (𝓝 (∫ x, symmetricSlope φ x)) := by
  have ht : Tendsto (fun ε => ∫ x, symmetricSlope φ x * (x * oddKernel ε x))
      (𝓝[>] 0) (𝓝 (∫ x, symmetricSlope φ x)) := by
    apply tendsto_integral_filter_of_dominated_convergence _ _ _ hφ.slope_integrable.norm
    · filter_upwards [Measure.ae_ne (volume : Measure ℝ) 0] with x hx
      have hc : ContinuousAt (fun e => symmetricSlope φ x * (x * oddKernel e x)) 0 := by
        unfold oddKernel
        exact continuousAt_const.mul (continuousAt_const.mul
          (continuousAt_const.div (by fun_prop) (by simp [hx])))
      have he : x * oddKernel 0 x = 1 := by unfold oddKernel; field_simp; ring
      simpa only [he, mul_one] using hc.continuousWithinAt (s := Ioi 0) |>.tendsto
    · exact .of_forall fun e => hφ.slope_integrable.aestronglyMeasurable.mul
        (show Measurable (fun x => x * oddKernel e x) by unfold oddKernel; fun_prop).aestronglyMeasurable
    · refine .of_forall fun e => .of_forall fun x => ?_
      rw [norm_mul]
      apply mul_le_of_le_one_right (norm_nonneg _)
      rw [oddKernel, ← mul_div_assoc, ← sq, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact div_le_one_of_le₀ (by nlinarith) (by positivity)
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  symm
  apply pair_odd (fun x => by simp [oddKernel, neg_div])
  apply (hφ.1.continuous.integrable_of_hasCompactSupport hφ.compact).mul_bdd _
    (.of_forall (oddKernel_bound hε))
  exact (show Measurable (oddKernel ε) by unfold oddKernel; fun_prop).aestronglyMeasurable

/-- On smooth tests the symmetric truncations and the Abel regularisation have
the same limit, with no freedom to add a point mass at the origin. -/
theorem principal_value (hφ : Test R φ) :
    Tendsto (fun ε => ∫ x in {x : ℝ | ε < |x|}, φ x * (1 / x)) (𝓝[>] 0)
      (𝓝 (∫ k in Ioi (0 : ℝ), action (sine k) φ)) := by
  rw [tendsto_nhds_unique (abel_tendsto hφ) (abel_slope hφ)]
  have ht : Tendsto (fun ε => ∫ x, {x : ℝ | ε < |x|}.indicator (symmetricSlope φ) x)
      (𝓝[>] 0) (𝓝 (∫ x, symmetricSlope φ x)) := by
    apply tendsto_integral_filter_of_dominated_convergence _ _ _ hφ.slope_integrable.norm
    · filter_upwards [Measure.ae_ne (volume : Measure ℝ) 0] with x hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (abs_pos.mpr hx)] with e he
      exact (indicator_of_mem (show x ∈ {x : ℝ | e < |x|} from he.2) _).symm
    · exact .of_forall fun _ => hφ.slope_integrable.aestronglyMeasurable.indicator
        (measurableSet_lt measurable_const measurable_id.abs)
    · refine .of_forall fun e => .of_forall fun x => ?_
      simp only [indicator]
      split <;> simp
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with e he
  have hpos : 0 < e := he
  let S := {x : ℝ | e < |x|}
  have hm : MeasurableSet S := measurableSet_lt measurable_const measurable_id.abs
  let K := S.indicator (fun x => 1 / x)
  have ho (x : ℝ) : K (-x) = -K x := by
    by_cases hx : e < |x| <;> simp [K, S, hx]
  have hi : Integrable (fun x => φ x * K x) := by
    apply (hφ.1.continuous.integrable_of_hasCompactSupport hφ.compact).mul_bdd (c := 1 / e)
    · exact ((measurable_const.div measurable_id).indicator hm).aestronglyMeasurable
    refine .of_forall fun x => ?_
    by_cases hx : x ∈ S
    · rw [show K x = 1 / x from indicator_of_mem hx _, Real.norm_eq_abs, abs_div, abs_one]
      exact one_div_le_one_div_of_le hpos (le_of_lt hx)
    · rw [show K x = 0 from indicator_of_notMem hx _, norm_zero]
      positivity
  calc
    _ = ∫ x, symmetricSlope φ x * (x * K x) := by
      apply integral_congr_ae
      refine .of_forall fun x => ?_
      dsimp only
      by_cases hx : x ∈ S
      · have hn : x ≠ 0 := abs_pos.mp (hpos.trans hx)
        rw [indicator_of_mem hx, show K x = 1 / x from indicator_of_mem hx _,
          mul_one_div_cancel hn, mul_one]
      · rw [indicator_of_notMem hx, show K x = 0 from indicator_of_notMem hx _, mul_zero, mul_zero]
    _ = ∫ x, φ x * K x := (pair_odd ho hi).symm
    _ = _ := by
      rw [← integral_indicator hm]
      apply integral_congr_ae
      refine .of_forall fun x => ?_
      by_cases hx : x ∈ S <;> simp [K, hx]

/-- The even spectral kernel as a symmetric principal value on arbitrary smooth
tests. The sign is the one for the test operator D(D²−1)ⁿ. -/
theorem principal_value_kernel (hφ : Test R φ) (n : ℕ) :
    Tendsto (fun ε => ∫ u in {u : ℝ | ε < |u|},
      Real.exp (-u) * kernelOp n φ u * (1 / u)) (𝓝[>] 0)
      (𝓝 ((-1 : ℝ) ^ (n + 1) * spectrum n φ)) := by
  have ht := hφ.kernelOp_test n
  have hw : Test R (fun u => Real.exp (-u) * kernelOp n φ u) :=
    ⟨(by fun_prop : ContDiff ℝ ∞ (fun u : ℝ => Real.exp (-u))).mul ht.1,
      tsupport_mul_subset_right.trans ht.2⟩
  have hk : Tendsto (fun ε => ∫ u, Real.exp (-u) * kernelOp n φ u * oddKernel ε u)
      (𝓝[>] 0) (𝓝 ((-1 : ℝ) ^ (n + 1) * spectrum n φ)) := by
    simpa only [mul_comm] using kernel_identity hφ n
  have hp := principal_value hw
  rw [tendsto_nhds_unique (abel_tendsto hw) hk] at hp
  exact hp

end Stacks.Even
end
