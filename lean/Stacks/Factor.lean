-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis

@[expose] public noncomputable section

open Filter Topology
open scoped ComplexConjugate

namespace Stacks.Factor

/-- Fill in the quotient at zero with the local analytic factor. -/
private theorem dividePower {l : ℕ} {A : ℂ → ℂ} (ha : Differentiable ℂ A)
    (hz : ∀ j < l, iteratedDeriv j A 0 = 0) :
    ∃ U : ℂ → ℂ, Differentiable ℂ U ∧ ∀ z, A z = z ^ l * U z := by
  have han := ha.analyticAt 0
  obtain ⟨g, hg, he⟩ := (natCast_le_analyticOrderAt han).mp
    ((natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero han).mpr hz)
  simp only [sub_zero, smul_eq_mul] at he
  let U : ℂ → ℂ := fun z => if z = 0 then g z else A z / z ^ l
  refine ⟨U, ?_, ?_⟩
  · intro z
    by_cases h : z = 0
    · subst z
      refine hg.differentiableAt.congr_of_eventuallyEq ?_
      filter_upwards [he] with w hw
      by_cases hw' : w = 0
      · simp [U, hw']
      · rw [show U w = A w / w ^ l from ite_eq_right hw', hw,
          mul_div_cancel_left₀ _ (pow_ne_zero l hw')]
    · have hd : DifferentiableAt ℂ (fun w => A w / w ^ l) z :=
        (ha z).div (differentiableAt_id.pow l) (pow_ne_zero l h)
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [eventually_ne_nhds h] with w hw using ite_eq_right hw
  · intro z
    by_cases h : z = 0
    · subst z
      simpa [U] using he.self_of_nhds
    · simp only [U, ite_eq_right h, mul_div_cancel₀ _ (pow_ne_zero l h)]

/-- An even entire function descends through the squaring map. -/
private theorem descend {U : ℂ → ℂ} (hu : Differentiable ℂ U)
    (heven : ∀ z, U (-z) = U z) :
    ∃ V : ℂ → ℂ, Differentiable ℂ V ∧ ∀ z, V (z ^ 2) = U z := by
  let root := fun z : ℂ => z ^ ((2 : ℕ)⁻¹ : ℂ)
  have hs (z : ℂ) : root z ^ 2 = z := Complex.cpow_nat_inv_pow _ two_ne_zero
  let V := fun z => U (root z)
  have hV (z : ℂ) : V (z ^ 2) = U z := by
    unfold V
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hs (z ^ 2)) with h | h
    · rw [h]
    · rw [h, heven]
  refine ⟨V, ?_, hV⟩
  have hder (z : ℂ) (hz : z ≠ 0) : DifferentiableAt ℂ V z := by
    let w := fun t : ℂ => root z * (t / z) ^ ((2 : ℕ)⁻¹ : ℂ)
    have hw : DifferentiableAt ℂ w z := by
      have hd : DifferentiableAt ℂ (fun t => t / z) z := by fun_prop
      exact (hd.cpow_const (by rw [div_self hz]; exact Complex.one_mem_slitPlane)).const_mul _
    have hw2 (t) : w t ^ 2 = t := by
      unfold w
      rw [mul_pow, hs, Complex.cpow_nat_inv_pow _ two_ne_zero, mul_div_cancel₀ _ hz]
    refine ((hu (w z)).comp z hw).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    exact (congrArg V (hw2 t)).symm.trans (hV (w t))
  intro z
  by_cases hz : z = 0
  · subst z
    refine (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
      (Eventually.mono self_mem_nhdsWithin hder) ?_).differentiableAt
    have ht : Tendsto root (𝓝 0) (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      have h : Tendsto (fun z => ‖root z‖ ^ 2) (𝓝 0) (𝓝 0) := by
        simp_rw [← norm_pow, hs]
        simpa using (continuous_norm : Continuous (fun z : ℂ => ‖z‖)).tendsto 0
      simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using h.sqrt
    have h0 : V 0 = U 0 := by simpa using hV 0
    rw [ContinuousAt, h0]
    exact (hu.continuous.tendsto 0).comp ht
  exact hder z hz

/-- Division costs at most a change of the constant on the unit disk. -/
private theorem quotientBound {l : ℕ} {A U : ℂ → ℂ} {B : ℝ} (hb : 0 < B)
    (hc : ∃ C : ℝ, 0 < C ∧ ∀ z, ‖A z‖ ≤ C * Real.exp (B * |z.im|))
    (hu : Differentiable ℂ U) (he : ∀ z, A z = z ^ l * U z) :
    ∃ C : ℝ, 0 < C ∧ ∀ z, ‖U z‖ ≤ C * Real.exp (B * |z.im|) := by
  obtain ⟨C, hC, hA⟩ := hc
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    hu.continuous.continuousOn
  have hpos : 0 < max C M := hC.trans_le (le_max_left _ _)
  refine ⟨max C M, hpos, fun z => ?_⟩
  rcases le_total ‖z‖ 1 with hz | hz
  · have hmem : z ∈ Metric.closedBall (0 : ℂ) 1 := by
      rwa [Metric.mem_closedBall, dist_zero_right]
    exact ((hM z hmem).trans (le_max_right C M)).trans
      (le_mul_of_one_le_right hpos.le (Real.one_le_exp (mul_nonneg hb.le (abs_nonneg _))))
  · calc
      ‖U z‖ ≤ ‖z‖ ^ l * ‖U z‖ := le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hz)
      _ = ‖A z‖ := by rw [he, norm_mul, norm_pow]
      _ ≤ C * Real.exp (B * |z.im|) := hA z
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le

theorem factor {l : ℕ} {A : ℂ → ℂ} {B : ℝ} (hb : 0 < B)
    (ha : Differentiable ℂ A)
    (hc : ∃ C : ℝ, 0 < C ∧ ∀ z, ‖A z‖ ≤ C * Real.exp (B * |z.im|))
    (hp : ∀ z, A (-z) = (-1:ℂ)^l * A z)
    (hz : ∀ j < l, iteratedDeriv j A 0 = 0) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ (∀ t : ℝ, (F t).im = 0) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, ‖F (z^2)‖ ≤ C * Real.exp (B * |z.im|)) ∧
      ∀ t : ℝ, (A t).re = t^l * (F (t^2 : ℂ)).re := by
  obtain ⟨U, hu, he⟩ := dividePower ha hz
  have heven (z : ℂ) : U (-z) = U z := by
    by_cases h : z = 0
    · simp [h]
    apply mul_left_cancel₀ (pow_ne_zero l (neg_ne_zero.mpr h))
    rw [← he, hp, he, ← neg_one_mul z, mul_pow, mul_assoc]
  obtain ⟨V, hv, hs⟩ := descend hu heven
  let F := fun s : ℂ => (V s + conj (V (conj s))) / 2
  have hreal (t : ℝ) : F t = ((V t).re : ℂ) := by
    unfold F
    rw [Complex.conj_ofReal, ← Complex.re_eq_add_conj]
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · have hd : Differentiable ℂ (conj ∘ V ∘ conj) :=
      fun s => differentiableAt_conj_conj_iff.mpr (hv (conj s))
    exact (hv.add hd).div_const _
  · intro t
    rw [hreal, Complex.ofReal_im]
  · obtain ⟨C, hC, hU⟩ := quotientBound hb hc hu he
    refine ⟨C, hC, fun z => ?_⟩
    have hconj := hU (conj z)
    rw [Complex.conj_im, abs_neg] at hconj
    unfold F
    rw [map_pow, hs, hs, norm_div, Complex.norm_two]
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    rw [mul_two]
    exact (norm_add_le _ _).trans (add_le_add (hU z) (by rwa [Complex.norm_conj]))
  · intro t
    have ht : F ((t : ℂ) ^ 2) = ((U t).re : ℂ) := by
      rw [← Complex.ofReal_pow, hreal, Complex.ofReal_pow, hs]
    rw [he, ht, ← Complex.ofReal_pow, Complex.re_ofReal_mul, Complex.ofReal_re]

end Stacks.Factor
