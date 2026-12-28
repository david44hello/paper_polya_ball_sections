-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.Thin
public import Stacks.IsoCutoff
public import Stacks.IsoDivergence

@[expose] public section

noncomputable section

open Drum MeasureTheory Set Real Filter Topology
open scoped ENNReal ContDiff

namespace Stacks.Iso

def line : ℝ ≃ₗᵢ[ℝ] Euc 1 := (OrthonormalBasis.singleton (Fin 1) ℝ).repr

theorem line_coord (s : ℝ) : line s 0 = s := OrthonormalBasis.singleton_repr _ _

theorem unitBallVol_line : unitBallVol 1 = 2 := by
  have h := line.measurePreserving.measure_preimage
    (Metric.isOpen_ball (x := (0 : Euc 1)) (ε := 1)).measurableSet.nullMeasurableSet
  have he : line ⁻¹' Metric.ball 0 1 = Metric.ball (0 : ℝ) 1 := by
    ext s
    simp [Metric.mem_ball]
  rw [he] at h
  rw [unitBallVol, ← h, Real.volume_ball]
  norm_num

theorem divergence_line {g : Euc 1 → Euc 1} (hg : ContDiff ℝ 1 g) (s : ℝ) :
    divergence g (line s) = deriv (fun r => g (line r) 0) s := by
  have h₁ : line 1 = EuclideanSpace.single 0 1 := by
    ext i
    fin_cases i
    simp [line_coord]
  have hd : HasDerivAt line (line 1) s :=
    line.toContinuousLinearEquiv.toContinuousLinearMap.hasDerivAt
  rw [divergence_eq hg, Fin.sum_univ_one, pd, ← h₁]
  exact (((coord_smooth hg 0).differentiable one_ne_zero (line s)).hasFDerivAt.comp_hasDerivAt
    s hd).deriv.symm

variable {S : Set (Euc 1)}

/-- A bounded scalar field whose derivative vanishes off the set gives a
perimeter test. The bump is identically one on a neighborhood of the set,
so the divergence on the set is unchanged. -/
theorem line_test (hS : IsOpen S) (hb : Bornology.IsBounded S)
    {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u) (hu1 : ∀ s, |u s| ≤ 1)
    (hz : ∀ s, line s ∉ S → deriv u s = 0) :
    ENNReal.ofReal (∫ s, deriv u s) ≤ Domain.perimeter S := by
  obtain ⟨R, hR, hs⟩ := hb.subset_ball_lt 0 0
  let b : ContDiffBump (0 : Euc 1) := ⟨R, R + 1, hR, by linarith⟩
  let g : Euc 1 → Euc 1 := fun x => line (b x * u (line.symm x))
  have hg : ContDiff ℝ 1 g := line.contDiff.comp (b.contDiff.mul (hu.comp line.symm.contDiff))
  have hc : HasCompactSupport g :=
    (b.hasCompactSupport.mul_right (f' := u ∘ line.symm)).comp_left (g := line) (map_zero _)
  have h₁ (x : Euc 1) : ‖g x‖ ≤ 1 := by
    unfold g
    rw [line.norm_map, Real.norm_eq_abs, abs_mul, abs_of_nonneg b.nonneg]
    exact (mul_le_of_le_one_left (abs_nonneg _) b.le_one).trans (hu1 _)
  have he (s : ℝ) : S.indicator (divergence g) (line s) = deriv u s := by
    by_cases h : line s ∈ S
    · rw [indicator_of_mem h, divergence_line hg]
      apply EventuallyEq.deriv_eq
      have hnear := (b.eventuallyEq_one_of_mem_ball (hs h)).comp_tendsto
        (line.continuous.tendsto s)
      filter_upwards [hnear] with r hr
      change b (line r) = 1 at hr
      simp only [g, line_coord, hr, line.symm_apply_apply, one_mul]
    · rw [indicator_of_notMem h, hz s h]
  have hi : (∫ x in S, divergence g x) = ∫ s, deriv u s := by
    rw [← integral_indicator hS.measurableSet,
      ← line.measurePreserving.integral_comp line.toHomeomorph.measurableEmbedding]
    exact integral_congr_ae (ae_of_all _ he)
  rw [← hi]
  exact le_iSup_of_le g (le_iSup_of_le hg (le_iSup_of_le hc (le_iSup_of_le h₁ le_rfl)))

/-- Every nonempty bounded open set on the line has perimeter at least
two. Place a smooth transition from −1 to 1 inside just one open interval
of the set and compute its total derivative by the fundamental theorem. -/
theorem line_perimeter (hS : IsOpen S) (hb : Bornology.IsBounded S) (hne : S.Nonempty) :
    2 ≤ Domain.perimeter S := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨c, rfl⟩ := line.surjective x
  obtain ⟨r, hr, hrS⟩ := Metric.isOpen_iff.mp (hS.preimage line.continuous) c hx
  obtain ⟨n, hn⟩ := (step_eventually_one hr).exists
  let u : ℝ → ℝ := fun s => 2 * step n (s - c) - 1
  have hu : ContDiff ℝ 1 u :=
    (contDiff_const.mul ((step_smooth n).comp (contDiff_id.sub contDiff_const))).sub contDiff_const
  have hu1 (s : ℝ) : |u s| ≤ 1 := by
    have h₀ : 0 ≤ step n (s - c) := smoothTransition.nonneg _
    have h₁ : step n (s - c) ≤ 1 := smoothTransition.le_one _
    unfold u
    rw [abs_le]
    constructor <;> linarith
  have hd (s : ℝ) : deriv u s = 2 * deriv (step n) (s - c) := by
    have h := ((step_smooth n).differentiable one_ne_zero (s - c)).hasDerivAt.comp s
      ((hasDerivAt_id' s).sub_const c)
    simpa only [mul_one] using! ((h.const_mul 2).sub_const 1).deriv
  have hz (s : ℝ) (hs : line s ∉ S) : deriv u s = 0 := by
    rw [hd]
    rcases le_total (s - c) 0 with h | h
    · rw [step_deriv_zero n h, mul_zero]
    have hl : r ≤ s - c := by
      by_contra! hlt
      exact hs (hrS (by rwa [Metric.mem_ball, Real.dist_eq, abs_of_nonneg h]))
    have he : step n (s - c) = 1 :=
      le_antisymm (smoothTransition.le_one _) (hn.ge.trans (step_mono n hl))
    rw [step_deriv_at_one n he, mul_zero]
  have h := line_test hS hb hu hu1 hz
  simp_rw [hd] at h
  rw [integral_const_mul, integral_sub_right_eq_self (deriv (step n)) c,
    integral_step_deriv, mul_one] at h
  simpa using h

end Stacks.Iso
