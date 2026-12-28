-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Drum.Analysis

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology

namespace Stacks.Packets

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Eventual measurability suffices for the limsup, since we can replace a finite prefix. -/
private theorem measurable_row_limsup {f : ℕ → α → ℝ}
    (hm : ∀ᶠ j in atTop, AEStronglyMeasurable (f j) μ) :
    AEStronglyMeasurable (fun x => limsup (fun j => |f j x|) atTop) μ := by
  obtain ⟨J, hJ⟩ := eventually_atTop.1 hm
  let u (j : ℕ) (x : α) := |f (max j J) x|
  have hu : ∀ j, AEMeasurable (u j) μ :=
    fun j => (hJ _ (le_max_right j J)).aemeasurable.abs
  refine (AEMeasurable.limsup hu).aestronglyMeasurable.congr (Eventually.of_forall fun x => ?_)
  apply limsup_congr
  filter_upwards [eventually_ge_atTop J] with j hj
  simp only [u, max_eq_left hj]

private theorem abs_limsup_le_of_eventually {u : ℕ → ℝ} {A : ℝ}
    (h : ∀ᶠ j in atTop, |u j| ≤ A) :
    |limsup (fun j => |u j|) atTop| ≤ A := by
  have h₀ : 0 ≤ limsup (fun j => |u j|) atTop :=
    le_limsup_of_frequently_le (Eventually.of_forall fun j => abs_nonneg (u j)).frequently
      (isBoundedUnder_of_eventually_le h)
  rw [abs_of_nonneg h₀]
  exact limsup_le_of_le (isCoboundedUnder_le_of_le atTop fun j => abs_nonneg (u j)) h

/-- Taking the maximum of each absolute value with the row limsup gives a majorant
that converges almost everywhere to that limsup. -/
private theorem eventually_integral_le_of_limsup [IsFiniteMeasure μ] {f : ℕ → α → ℝ}
    {C A ε : ℝ}
    (hc : ∀ᶠ j in atTop, AEStronglyMeasurable (f j) μ ∧ ∀ᵐ x ∂μ, |f j x| ≤ C)
    (ha : ∀ᵐ x ∂μ, ∀ᶠ j in atTop, |f j x| ≤ A)
    (hε : (∫ x, limsup (fun j => |f j x|) atTop ∂μ) < ε) :
    ∀ᶠ j in atTop, (∫ x, |f j x| ∂μ) ≤ ε := by
  let g (x : α) := limsup (fun j => |f j x|) atTop
  let G (j : ℕ) (x : α) := max |f j x| (g x)
  have hg : AEStronglyMeasurable g μ := measurable_row_limsup (hc.mono fun _ hj => hj.1)
  have hm : ∀ᶠ j in atTop, AEStronglyMeasurable (G j) μ := by
    filter_upwards [hc] with j hj
    exact hj.1.aemeasurable.abs.aestronglyMeasurable.sup hg
  have hb : ∀ᶠ j in atTop, ∀ᵐ x ∂μ, ‖G j x‖ ≤ max C A := by
    filter_upwards [hc] with j hj
    filter_upwards [hj.2, ha] with x hC hA
    have h₀ : 0 ≤ G j x := (abs_nonneg _).trans (le_max_left _ _)
    rw [Real.norm_eq_abs, abs_of_nonneg h₀]
    exact max_le_max hC ((le_abs_self _).trans (abs_limsup_le_of_eventually hA))
  have ht : Tendsto (fun j => ∫ x, G j x ∂μ) atTop (𝓝 (∫ x, g x ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ hm hb (integrable_const _) ?_
    filter_upwards [ha] with x hx
    refine tendsto_order.2 ⟨fun b hb => Eventually.of_forall fun j =>
      hb.trans_le (le_max_right _ _), ?_⟩
    intro b hb
    filter_upwards [eventually_lt_of_limsup_lt hb (isBoundedUnder_of_eventually_le hx)] with j hj
    exact max_lt_iff.mpr ⟨hj, hb⟩
  filter_upwards [hm, hb, ht.eventually (gt_mem_nhds hε)] with j hjm hjb hj
  have hi : Integrable (G j) μ := (integrable_const _).mono' hjm hjb
  exact (integral_mono_of_nonneg (ae_of_all μ fun x => abs_nonneg (f j x)) hi
    (ae_of_all μ fun x => le_max_left _ _)).trans hj.le

/-- Iterated dominated convergence for the packet estimates. The bound `C` may depend
on the row `n`. The bound `A` is common to all sufficiently large rows, but the index
from which it holds may depend on both `n` and `x`. -/
theorem double_limit {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {F : ℕ → ℕ → α → ℝ}
    (hc : ∀ᶠ n in atTop, ∃ C : ℝ, ∀ᶠ j in atTop, AEStronglyMeasurable (F n j) μ ∧
      ∀ᵐ x ∂μ, |F n j x| ≤ C)
    {A : ℝ} (ha : ∀ᶠ n in atTop, ∀ᵐ x ∂μ, ∀ᶠ j in atTop, |F n j x| ≤ A)
    (h : ∀ᵐ x ∂μ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ᶠ j in atTop, |F n j x| ≤ ε) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ᶠ j in atTop, (∫ x, |F n j x| ∂μ) ≤ ε := by
  let g (n : ℕ) (x : α) := limsup (fun j => |F n j x|) atTop
  have ht : Tendsto (fun n => ∫ x, g n x ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero α ℝ (μ := μ)]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => A) ?_ ?_
      (integrable_const _) ?_
    · filter_upwards [hc] with n hn
      obtain ⟨C, hC⟩ := hn
      exact measurable_row_limsup (hC.mono fun _ hj => hj.1)
    · filter_upwards [ha] with n hn
      filter_upwards [hn] with x hx
      rw [Real.norm_eq_abs]
      exact abs_limsup_le_of_eventually hx
    · filter_upwards [h] with x hx
      refine Metric.tendsto_nhds.2 fun ε hε => ?_
      filter_upwards [hx (ε / 2) (half_pos hε)] with n hn
      rw [Real.dist_eq, sub_zero]
      exact (abs_limsup_le_of_eventually hn).trans_lt (half_lt_self hε)
  intro ε hε
  filter_upwards [hc, ha, ht.eventually (gt_mem_nhds hε)] with n hn hA hεn
  obtain ⟨C, hC⟩ := hn
  exact eventually_integral_le_of_limsup hC hA hεn

end Stacks.Packets
