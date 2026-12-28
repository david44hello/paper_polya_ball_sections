-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.Thin
public import Stacks.SectionBVField

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology Drum Real
open scoped ENNReal ContDiff RealInnerProductSpace

namespace Stacks.SectionBV

/-! ## Passing from smooth tests to section indicators

The scalar tests can be chosen equal to one on any prescribed compact
subset of the section. We use compact exhaustion in both the section and
the displacement variable to keep the averaged vector fields admissible. -/

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

variable {S : Set F} {c : ℝ}

theorem div_le_perimeter (hp : Domain.perimeter S ≠ ⊤) (hc : 0 < c)
    {g : F → F} (hd : ContDiff ℝ 1 g) (hs : HasCompactSupport g) (hg : ∀ x, ‖g x‖ ≤ c) :
    (∫ x in S, tr F (fderiv ℝ g x)) ≤ c * (Domain.perimeter S).toReal := by
  let u := c⁻¹ • g
  have hud : ContDiff ℝ 1 u := contDiff_const.smul hd
  have hus : HasCompactSupport u := hs.comp_left (g := fun y => c⁻¹ • y) (by simp)
  have hub (x : F) : ‖u x‖ ≤ 1 := by
    change ‖c⁻¹ • g x‖ ≤ 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc), inv_mul_le_iff₀ hc, mul_one]
    exact hg x
  have hu : (∫ x in S, tr F (fderiv ℝ u x)) ≤ (Domain.perimeter S).toReal := by
    apply (ENNReal.ofReal_le_iff_le_toReal hp).mp
    exact le_iSup_of_le u <| le_iSup_of_le hud <| le_iSup_of_le hus <|
      le_iSup_of_le hub le_rfl
  have hder (x : F) : tr F (fderiv ℝ u x) = c⁻¹ * tr F (fderiv ℝ g x) := by
    rw [show fderiv ℝ u x = c⁻¹ • fderiv ℝ g x from
      (((hd.differentiable one_ne_zero) x).hasFDerivAt.const_smul c⁻¹).fderiv,
      map_smul, smul_eq_mul]
  simp_rw [hder, integral_const_mul] at hu
  exact (inv_mul_le_iff₀ hc).mp hu

omit [MeasurableSpace F] [BorelSpace F] in
/-- Exhaust the open set with compact plateaux of smooth functions in [0,1].
The approximations eventually agree with the indicator at every point. -/
theorem plateau_sequence (ho : IsOpen S) :
    ∃ f : ℕ → F → ℝ, (∀ i, ContDiff ℝ 1 (f i)) ∧ (∀ i, HasCompactSupport (f i)) ∧
      (∀ i x, f i x ∈ Icc (0:ℝ) 1) ∧
      ∀ x, ∀ᶠ i in atTop, f i x = S.indicator (fun _ => (1:ℝ)) x := by
  let := ho.locallyCompactSpace
  let C (i : ℕ) := (Subtype.val : S → F) '' compactCovering S i
  have hex (i : ℕ) : ∃ g : F → ℝ, ContDiff ℝ 1 g ∧ HasCompactSupport g ∧
      (∀ x, g x ∈ Icc (0:ℝ) 1) ∧ (∀ x ∈ C i, g x = 1) ∧ Function.support g ⊆ S := by
    have hC : IsCompact (C i) := (isCompact_compactCovering S i).image continuous_subtypeVal
    obtain ⟨R,hR⟩ := hC.isBounded.subset_ball 0
    have hsub : C i ⊆ S ∩ Metric.ball 0 R := by
      rintro _ ⟨x,hx,rfl⟩
      exact ⟨x.property, hR ⟨x,hx,rfl⟩⟩
    obtain ⟨g,hd,hg,hsp,heq⟩ := exists_contDiff_support_eq_eq_one_iff (n := 1)
      (ho.inter Metric.isOpen_ball) hC.isClosed hsub
    have hbd : Bornology.IsBounded (Function.support g) := by
      rw [hsp]
      exact Metric.isBounded_ball.subset inter_subset_right
    exact ⟨g,hd,hbd.isCompact_closure,(fun x => hg ⟨x,rfl⟩),
      (fun x hx => (heq x).mp hx), hsp.subset.trans inter_subset_left⟩
  choose f hd hs hb hon hsub using hex
  refine ⟨f,hd,hs,hb,fun x => ?_⟩
  by_cases hx : x ∈ S
  · obtain ⟨i,hi⟩ := exists_mem_compactCovering (⟨x,hx⟩ : S)
    filter_upwards [eventually_ge_atTop i] with j hj
    rw [indicator_of_mem hx]
    exact hon j x ⟨⟨x,hx⟩,compactCovering_subset S hj hi,rfl⟩
  · filter_upwards with j
    rw [indicator_of_notMem hx]
    exact by_contra fun hn => hx (hsub j hn)

omit [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem jump_bound {f : F → ℝ} (hf : ∀ y, f y ∈ Icc (0:ℝ) 1) (x v : F) :
    ‖jump f x v‖ ≤ 2 := by
  obtain ⟨h₁,h₂⟩ := hf x
  obtain ⟨h₃,h₄⟩ := hf (x + v)
  obtain ⟨h₅,h₆⟩ := hf (x - v)
  rw [Real.norm_eq_abs, abs_le, jump]
  constructor <;> linarith

variable (ν : Measure F) [IsFiniteMeasure ν]

/-- The estimate with smooth scalar tests and translations restricted to a compact set. -/
theorem smooth_jump_le (hs : volume S < ⊤) (hp : Domain.perimeter S ≠ ⊤)
    (hc : 0 < c) (hm : ∀ n : F, ‖n‖ = 1 → Integrable (fun v => |⟪v,n⟫|) ν ∧
      (∫ v, |⟪v,n⟫| ∂ν) ≤ c)
    {K : Set F} (hK : IsCompact K) {f : F → ℝ}
    (hd : ContDiff ℝ 1 f) (hsupp : HasCompactSupport f) (hf : ∀ x, f x ∈ Icc (0:ℝ) 1) :
    (∫ p : F × F in univ ×ˢ K, jump f p.1 p.2 ∂(volume.restrict S).prod ν) ≤
      c * (Domain.perimeter S).toReal := by
  have : IsFiniteMeasure (volume.restrict S) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have hi : Integrable (fun p : F × F => jump f p.1 p.2) ((volume.restrict S).prod ν) := by
    have h := hd.continuous
    exact (integrable_const (2:ℝ)).mono'
      (show Continuous (fun p : F × F => jump f p.1 p.2) by unfold jump; fun_prop).aestronglyMeasurable
      (ae_of_all _ fun p => jump_bound hf p.1 p.2)
  rw [setIntegral_prod _ hi.integrableOn, setIntegral_univ]
  simp_rw [← divergence_field ν hK hd]
  exact div_le_perimeter hp hc (field_smooth ν hK hd) (field_support ν hK hsupp)
    (field_bound ν hc.le hm hK hd hf)

/-- Bound the indicator jump directly from the divergence definition of perimeter.
The same sequence exhausts the translation space and approximates the indicator. -/
theorem indicator_jump_le (ho : IsOpen S) (hs : volume S < ⊤) (hp : Domain.perimeter S ≠ ⊤)
    (hc : 0 < c) (hm : ∀ n : F, ‖n‖ = 1 → Integrable (fun v => |⟪v,n⟫|) ν ∧
      (∫ v, |⟪v,n⟫| ∂ν) ≤ c) :
    (∫ p : F × F, jump (S.indicator (fun _ => (1:ℝ))) p.1 p.2 ∂(volume.restrict S).prod ν) ≤
      c * (Domain.perimeter S).toReal := by
  have : IsFiniteMeasure (volume.restrict S) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  let μ := (volume.restrict S).prod ν
  obtain ⟨f,hd,hsupp,hb,heq⟩ := plateau_sequence ho
  let G (i : ℕ) := (univ ×ˢ compactCovering F i).indicator
    (fun p : F × F => jump (f i) p.1 p.2)
  have hg (i : ℕ) : AEStronglyMeasurable (G i) μ := by
    have h := (hd i).continuous
    have hj : Continuous (fun p : F × F => jump (f i) p.1 p.2) := by unfold jump; fun_prop
    exact (hj.measurable.indicator
      (MeasurableSet.univ.prod (isCompact_compactCovering F i).measurableSet)).aestronglyMeasurable
  have hbd (i : ℕ) : ∀ᵐ p ∂μ, ‖G i p‖ ≤ (2:ℝ) := by
    filter_upwards with p
    by_cases hp : p ∈ univ ×ˢ compactCovering F i
    · unfold G
      rw [indicator_of_mem hp]
      exact jump_bound (hb i) _ _
    simp [G, indicator_of_notMem hp]
  have hlim : ∀ᵐ p ∂μ, Tendsto (fun i => G i p) atTop
      (𝓝 (jump (S.indicator (fun _ => (1:ℝ))) p.1 p.2)) := by
    filter_upwards with p
    obtain ⟨i,hi⟩ := exists_mem_compactCovering p.2
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop i, heq p.1, heq (p.1 + p.2), heq (p.1 - p.2)]
      with j hj h₁ h₂ h₃
    have hmem : p ∈ univ ×ˢ compactCovering F j :=
      ⟨mem_univ _, compactCovering_subset F hj hi⟩
    simp only [G, indicator_of_mem hmem, jump, h₁, h₂, h₃]
  have ht := tendsto_integral_of_dominated_convergence (fun _ => 2) hg
    (integrable_const _) hbd hlim
  apply le_of_tendsto ht
  filter_upwards with i
  unfold G
  rw [integral_indicator (MeasurableSet.univ.prod (isCompact_compactCovering F i).measurableSet)]
  exact smooth_jump_le ν hs hp hc hm (isCompact_compactCovering F i) (hd i) (hsupp i) (hb i)

end Stacks.SectionBV
end
