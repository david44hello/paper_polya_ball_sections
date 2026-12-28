-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.Core
public import Drum.Analysis

@[expose] public noncomputable section
open Drum MeasureTheory Filter Topology Set
open scoped ContDiff RealInnerProductSpace

namespace Stacks.Micro

section Inversion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : E → E} {S : Set E} {a : E}

private theorem motion_derivative (hH : ContDiff ℝ ∞ H)
    (ha : IsUnit (fderiv ℝ H a)) :
    ∃ e : E ≃L[ℝ] E, HasFDerivAt H (e : E →L[ℝ] E) a := by
  obtain ⟨u, hu⟩ := ha
  refine ⟨ContinuousLinearEquiv.ofUnit u, ?_⟩
  exact (hH.differentiable (by simp) a).hasFDerivAt.congr_fderiv hu.symm

variable [CompleteSpace E]

-- On the image of an injectivity neighborhood, the chosen inverse agrees
-- locally with the smooth inverse provided by the inverse function theorem.
private theorem motion_inv_smooth (hH : ContDiff ℝ ∞ H) (hi : InjOn H S)
    (hs : S ∈ 𝓝 a) (ha : IsUnit (fderiv ℝ H a)) :
    ContDiffAt ℝ ∞ (Function.invFunOn H S) (H a) := by
  obtain ⟨e, he⟩ := motion_derivative hH ha
  have h := hH.contDiffAt (x := a)
  let g := h.toOpenPartialHomeomorph H he (by simp)
  have hg : a ∈ g.source := h.mem_toOpenPartialHomeomorph_source he (by simp)
  apply (h.to_localInverse he (by simp)).congr_of_eventuallyEq
  rw [← (h.hasStrictFDerivAt he (by simp)).map_nhds_eq_of_equiv]
  apply eventually_map.mpr
  filter_upwards [hs, g.open_source.mem_nhds hg] with z hz hzg
  exact (hi.leftInvOn_invFunOn hz).trans (g.left_inv hzg).symm

private theorem motion_inverse {L : Set E} (hc : IsCompact L) (hH : ContDiff ℝ ∞ H)
    (hfix : ∀ a ∈ L, H a = a) (hd : ∀ a ∈ L, IsUnit (fderiv ℝ H a)) :
    ∃ J : E → E, ∀ a ∈ L, ∀ᶠ y in 𝓝 a,
      ContDiffAt ℝ ∞ J y ∧ H (J y) = y ∧ J (H y) = y := by
  have hi : InjOn H L := by
    intro a ha b hb hab
    rwa [hfix a ha, hfix b hb] at hab
  have hloc : ∀ a ∈ L, ∃ U ∈ 𝓝 a, InjOn H U := by
    intro a ha
    obtain ⟨e, he⟩ := motion_derivative hH (hd a ha)
    let g := hH.contDiffAt.toOpenPartialHomeomorph H he (by simp)
    have hg : a ∈ g.source := hH.contDiffAt.mem_toOpenPartialHomeomorph_source he (by simp)
    exact ⟨g.source, g.open_source.mem_nhds hg, g.injOn⟩
  obtain ⟨S, hS, hinj⟩ := hi.exists_mem_nhdsSet hc (fun _ _ => hH.continuous.continuousAt) hloc
  let J := Function.invFunOn H S
  refine ⟨J, fun a ha => ?_⟩
  have hs := mem_nhdsSet_iff_forall.mp hS a ha
  have hu : ∀ᶠ z in 𝓝 a, IsUnit (fderiv ℝ H z) :=
    (hH.continuous_fderiv (by simp)).continuousAt (Units.isOpen.mem_nhds (hd a ha))
  have hr : ∀ᶠ y in 𝓝 (H a), ContDiffAt ℝ ∞ J y ∧ H (J y) = y := by
    obtain ⟨e, he⟩ := motion_derivative hH (hd a ha)
    rw [← (hH.contDiffAt.hasStrictFDerivAt he (by simp)).map_nhds_eq_of_equiv]
    apply eventually_map.mpr
    filter_upwards [hu, eventually_eventually_nhds.mpr hs] with z hz hzs
    exact ⟨motion_inv_smooth hH hinj hzs hz,
      congrArg H (hinj.leftInvOn_invFunOn (mem_of_mem_nhds hzs))⟩
  rw [hfix a ha] at hr
  filter_upwards [hr, hs] with y hy hys
  exact ⟨hy.1, hy.2, hinj.leftInvOn_invFunOn hys⟩

end Inversion

variable {d : ℕ}

-- Extend the time parameter by a compactly supported smooth function while
-- keeping it zero on the whole zero section.
private theorem motion_cutoff {L : Set (Euc d × ℝ)} (hc : IsCompact L)
    {u : Euc d × ℝ → ℝ}
    (hu : ∀ a ∈ L, ∀ᶠ p in 𝓝 a, ContDiffAt ℝ ∞ u p ∧ (p.2 = 0 → u p = 0)) :
    ∃ t : Euc d × ℝ → ℝ, ContDiff ℝ ∞ t ∧ HasCompactSupport t ∧
      (∀ x, t (x, 0) = 0) ∧ ∀ a ∈ L, t =ᶠ[𝓝 a] u := by
  let U := {p : Euc d × ℝ | ContDiffAt ℝ ∞ u p ∧ (p.2 = 0 → u p = 0)}
  have hL : L ⊆ interior U := fun a ha => mem_interior_iff_mem_nhds.mpr (hu a ha)
  obtain ⟨W, hw, hlw, hwu, hcw⟩ :=
    exists_open_between_and_isCompact_closure hc isOpen_interior hL
  obtain ⟨V, hv, hlv, hvw, _⟩ := exists_open_between_and_isCompact_closure hc hw hlw
  obtain ⟨b, hb, _, hbs, hb1⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) hw isClosed_closure hvw
  have hs : tsupport b = closure W := by rw [tsupport, hbs]
  have hbc : HasCompactSupport b := by rw [HasCompactSupport, hs]; exact hcw
  refine ⟨fun p => b p * u p, ?_, hbc.mul_right, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro p
    by_cases hp : p ∈ tsupport b
    · have hp' : p ∈ U := interior_subset (hwu (hs ▸ hp))
      exact hb.contDiffAt.mul hp'.1
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hp] with q hq
      exact (congrArg (· * u q) hq).trans (zero_mul _)
  · intro x
    by_cases hx : (x, (0 : ℝ)) ∈ tsupport b
    · have hx' : (x, (0 : ℝ)) ∈ U := interior_subset (hwu (hs ▸ hx))
      exact mul_eq_zero_of_right _ (hx'.2 rfl)
    · exact mul_eq_zero_of_left (notMem_tsupport_iff_eventuallyEq.mp hx).eq_of_nhds _
  · intro a ha
    filter_upwards [hv.mem_nhds (hlv ha)] with p hp
    exact (congrArg (· * u p) ((hb1 p).mp (subset_closure hp))).trans (one_mul _)

private def motionHeight (f : Euc d → ℝ) (V : Euc d → Euc d) (p : Euc d × ℝ) :
    Euc d × ℝ :=
  (p.1, f (p.1 + p.2 • V p.1) - f p.1)

-- At time zero the spatial derivatives in the second component cancel.
-- The remaining diagonal entry is the derivative of f along V.
private theorem motion_height_unit {f : Euc d → ℝ} {V : Euc d → Euc d}
    (hf : ContDiff ℝ ∞ f) (hv : ContDiff ℝ ∞ V) (x : Euc d)
    (hn : fderiv ℝ f x (V x) ≠ 0) :
    IsUnit (fderiv ℝ (motionHeight f V) (x, 0)) := by
  let e := (ContinuousLinearEquiv.refl ℝ (Euc d)).prodCongr
    (LinearEquiv.smulOfNeZero ℝ ℝ (fderiv ℝ f x (V x)) hn).toContinuousLinearEquiv
  have h₁ := hasFDerivAt_fst (𝕜 := ℝ) (p := (x, (0 : ℝ)))
  have h₂ := hasFDerivAt_snd (𝕜 := ℝ) (p := (x, (0 : ℝ)))
  have hV := (hv.differentiable (by simp) x).hasFDerivAt.comp (x, (0 : ℝ)) h₁
  have hstep := h₁.add (h₂.smul hV)
  have hf₁ := (hf.differentiable (by simp) x).hasFDerivAt.comp (x, (0 : ℝ)) h₁
  have hf₂ := (hf.differentiable (by simp) _).hasFDerivAt.comp (x, (0 : ℝ)) hstep
  have hD : HasFDerivAt (motionHeight f V) (e : Euc d × ℝ →L[ℝ] Euc d × ℝ) (x, 0) := by
    apply (h₁.prodMk (hf₂.sub hf₁)).congr_fderiv
    apply ContinuousLinearMap.ext
    rintro ⟨y, s⟩
    apply Prod.ext
    · rfl
    · change fderiv ℝ f (x + (0 : ℝ) • V x)
          (y + ((0 : ℝ) • fderiv ℝ V x y + s • V x)) - fderiv ℝ f x y =
        fderiv ℝ f x (V x) * s
      rw [zero_smul, add_zero, zero_smul, zero_add, map_add, add_sub_cancel_left,
        map_smul, smul_eq_mul, mul_comm]
  exact ⟨e.toUnit, hD.fderiv.symm⟩

/-- A smooth motion near a compact set of regular points raises the value of
`f` by the time parameter. Its displacement has compact support in space-time. -/
theorem regular_motion {d : ℕ} {f : Euc d → ℝ} {K : Set (Euc d)} (hf : ContDiff ℝ ∞ f)
    (hc : IsCompact K) (hr : ∀ x ∈ K, fderiv ℝ f x ≠ 0) :
    ∃ G : Euc d × ℝ → Euc d, ContDiff ℝ ∞ G ∧ (∀ x, G (x,0) = x) ∧
      HasCompactSupport (fun p => G p - p.1) ∧
      ∀ x ∈ K, ∀ᶠ p in 𝓝 (x,(0:ℝ)), f (G p) = f p.1 + p.2 := by
  let V : Euc d → Euc d := fun x => (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ f x)
  have hv : ContDiff ℝ ∞ V :=
    (InnerProductSpace.toDual ℝ _).symm.contDiff.comp (hf.fderiv_right (by simp))
  have hn (x : Euc d) (hx : x ∈ K) : fderiv ℝ f x (V x) ≠ 0 := by
    have he : InnerProductSpace.toDual ℝ _ (V x) = fderiv ℝ f x :=
      (InnerProductSpace.toDual ℝ _).apply_symm_apply _
    have he' : ‖V x‖ = ‖fderiv ℝ f x‖ := (InnerProductSpace.toDual ℝ _).symm.norm_map _
    rw [← he, InnerProductSpace.toDual_apply_apply, real_inner_self_eq_norm_sq, he']
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr (hr x hx))
  let H := motionHeight f V
  have hH : ContDiff ℝ ∞ H :=
    contDiff_fst.prodMk ((hf.comp (contDiff_fst.add
      (contDiff_snd.smul (hv.comp contDiff_fst)))).sub (hf.comp contDiff_fst))
  have hzero (x : Euc d) : H (x, 0) = (x, 0) := by simp [H, motionHeight]
  let L := K ×ˢ {(0 : ℝ)}
  have hL : IsCompact L := hc.prod isCompact_singleton
  have hfL : ∀ a ∈ L, H a = a := by
    rintro ⟨x, s⟩ ⟨_, hs⟩
    change s = 0 at hs
    subst s
    exact hzero x
  have hd : ∀ a ∈ L, IsUnit (fderiv ℝ H a) := by
    rintro ⟨x, s⟩ ⟨hx, hs⟩
    change s = 0 at hs
    subst s
    exact motion_height_unit hf hv x (hn x hx)
  obtain ⟨J, hJ⟩ := motion_inverse hL hH hfL hd
  let u := fun p => (J p).2
  have hu : ∀ a ∈ L, ∀ᶠ p in 𝓝 a, ContDiffAt ℝ ∞ u p ∧ (p.2 = 0 → u p = 0) := by
    intro a ha
    filter_upwards [hJ a ha] with p hp
    refine ⟨hp.1.snd, ?_⟩
    rcases p with ⟨x, s⟩
    change s = 0 → (J (x, s)).2 = 0
    rintro rfl
    have h := hp.2.2
    rw [hzero] at h
    rw [h]
  obtain ⟨t, ht, htc, ht0, htu⟩ := motion_cutoff hL hu
  refine ⟨fun p => p.1 + t p • V p.1, contDiff_fst.add (ht.smul (hv.comp contDiff_fst)),
    fun x => by simp [ht0], ?_, ?_⟩
  · simp only [add_sub_cancel_left]
    exact htc.smul_right
  · intro x hx
    have ha : (x, (0 : ℝ)) ∈ L := ⟨hx, rfl⟩
    filter_upwards [htu _ ha, hJ _ ha] with p htp hp
    have h₁ := congrArg Prod.fst hp.2.1
    have h₂ := congrArg Prod.snd hp.2.1
    change (J p).1 = p.1 at h₁
    change f ((J p).1 + (J p).2 • V (J p).1) - f (J p).1 = p.2 at h₂
    rw [h₁] at h₂
    rw [htp, add_comm (f p.1)]
    exact sub_eq_iff_eq_add.mp h₂

end Stacks.Micro
