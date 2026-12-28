-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.BoxChange
public import Drum.Analysis

@[expose] public noncomputable section

open Set MeasureTheory Filter Topology
open scoped ContDiff RealInnerProductSpace NNReal

namespace Stacks.Boxes
open Stacks.Stretch Drum

namespace OuterMotion

variable {m : ℕ} {X : Set (Euc m)} {f : Euc m → ℝ}

/-- The negative gradient, cut off beyond a ball containing the closed section. -/
theorem outward_field (hb : Bornology.IsBounded X) (hf : Defines X f) :
    ∃ V : Euc m → Euc m, ContDiff ℝ ∞ V ∧ HasCompactSupport V ∧
      ∀ z ∈ frontier X, fderiv ℝ f z (V z) < 0 := by
  obtain ⟨R,hR,hs⟩ := hb.closure.subset_ball_lt 0 0
  let b : ContDiffBump (0 : Euc m) := ⟨R, R + 1, hR, by linarith⟩
  let v := fun z => (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ f z)
  have hv : ContDiff ℝ ∞ v :=
    (InnerProductSpace.toDual ℝ _).symm.contDiff.comp (hf.1.fderiv_right (by simp))
  refine ⟨fun z => b z • -v z, b.contDiff.smul hv.neg, b.hasCompactSupport.smul_right, ?_⟩
  intro z hz
  have he : InnerProductSpace.toDual ℝ _ (v z) = fderiv ℝ f z :=
    (InnerProductSpace.toDual ℝ _).apply_symm_apply _
  have hn : ‖v z‖ = ‖fderiv ℝ f z‖ := (InnerProductSpace.toDual ℝ _).symm.norm_map _
  change fderiv ℝ f z (b z • -v z) < 0
  rw [b.one_of_mem_closedBall (Metric.ball_subset_closedBall (hs hz.1)), one_smul,
    map_neg, neg_lt_zero, ← he, InnerProductSpace.toDual_apply_apply,
    real_inner_self_eq_norm_sq, hn]
  exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (hf.2.2 z hz))

variable {V : Euc m → Euc m}

/-- For an exterior starting point whose endpoint is in the closure, the
defining function would decrease all along the segment. The two time
variables in the tube control the endpoint and an arbitrary intermediate point. -/
theorem outside (ho : IsOpen X) (hf : Defines X f) (hv : Continuous V)
    (hc : HasCompactSupport V) (hn : ∀ z ∈ frontier X, fderiv ℝ f z (V z) < 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Ioo (0:ℝ) δ, ∀ z, z + t • V z ∈ closure X → z ∈ X := by
  let K := tsupport V ∩ Xᶜ
  have hK : IsCompact K := hc.inter_right ho.isClosed_compl
  let G := fun w : Euc m × ℝ × ℝ => w.1 + w.2.1 • V w.1
  let H := fun w : Euc m × ℝ × ℝ => w.1 + w.2.2 • V w.1
  let W := G ⁻¹' (closure X)ᶜ ∪ {w | fderiv ℝ f (H w) (V w.1) < 0}
  have hg : Continuous G := by unfold G; fun_prop
  have hh : Continuous H := by unfold H; fun_prop
  have hw : IsOpen W := (isClosed_closure.isOpen_compl.preimage hg).union
    (isOpen_lt (((hf.1.continuous_fderiv (by simp)).comp hh).clm_apply
      (hv.comp continuous_fst)) continuous_const)
  have sub : K ×ˢ {((0,0) : ℝ × ℝ)} ⊆ W := by
    rintro ⟨z,q⟩ ⟨hz,hq⟩
    change q = (0,0) at hq
    subst q
    by_cases h : z ∈ closure X
    · right
      simpa [H] using hn z ⟨h,fun hi => hz.2 (interior_subset hi)⟩
    · left
      simpa [G] using h
  obtain ⟨A,B,_,hb,ha,hb₀,hab⟩ := generalized_tube_lemma hK isCompact_singleton hw sub
  obtain ⟨δ,hδ,hd⟩ := Metric.isOpen_iff.mp hb _ (hb₀ (mem_singleton _))
  refine ⟨δ,hδ,?_⟩
  rintro t ⟨ht,ht'⟩ z hz
  by_contra hx
  have hs : z ∈ tsupport V := by
    by_contra he
    have hzero : V z = 0 := (notMem_tsupport_iff_eventuallyEq.mp he).eq_of_nhds
    simp only [hzero,smul_zero,add_zero] at hz
    have := hn z ⟨hz,fun hi => hx (interior_subset hi)⟩
    simp [hzero] at this
  let g := fun s : ℝ => f (z + s • V z)
  have dg (s : ℝ) : HasDerivAt g (fderiv ℝ f (z + s • V z) (V z)) s := by
    have hs' : HasDerivAt (fun r : ℝ => z + r • V z) (V z) s := by
      simpa using ((hasDerivAt_id' s).smul_const (V z)).const_add z
    exact (hf.1.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s hs'
  have hdec : StrictAntiOn g (Icc 0 t) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (continuous_iff_continuousAt.mpr
      (fun s => (dg s).continuousAt)).continuousOn
    intro s hs'
    have hst : s ∈ Icc 0 t := interior_subset hs'
    have hq : (t,s) ∈ B := by
      apply hd
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq,
        sub_zero, sub_zero, abs_of_pos ht, abs_of_nonneg hst.1]
      exact ⟨ht',hst.2.trans_lt ht'⟩
    have h := hab (show (z,t,s) ∈ A ×ˢ B from ⟨ha ⟨hs,hx⟩,hq⟩)
    rw [(dg s).deriv]
    exact h.resolve_left (fun he => he hz)
  have hlt := hdec (left_mem_Icc.mpr ht.le) (right_mem_Icc.mpr ht.le) ht
  have hpos : 0 < f z := by
    simpa [g] using (side hf hz).trans_lt hlt
  exact hx (by rw [hf.2.1]; exact hpos)

/-- A perturbation with derivative of norm at most one half has a global
inverse. Only continuity of this inverse is needed for trial transport. -/
theorem small_homeomorph {u : Euc m → Euc m} (hu : Differentiable ℝ u)
    (hb : ∀ z, ‖fderiv ℝ u z‖ ≤ 1/2) :
    ∃ e : Euc m ≃ₜ Euc m, ⇑e = fun z => z + u z := by
  let g := fun z => z + u z
  have hl (x y) : ‖u x - u y‖ ≤ 1/2 * ‖x - y‖ :=
    convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hu z) (fun z _ => hb z) (mem_univ y) (mem_univ x)
  have hlow (x y) : dist x y ≤ 2 * dist (g x) (g y) := by
    rw [dist_eq_norm,dist_eq_norm]
    have h := norm_sub_le (g x - g y) (u x - u y)
    rw [show g x - g y - (u x - u y) = x - y by unfold g; abel] at h
    linarith [hl x y]
  have hi : Function.Injective g := by
    intro x y h
    have := hlow x y
    rw [h,dist_self,mul_zero] at this
    exact dist_eq_zero.mp (le_antisymm this dist_nonneg)
  have hs : Function.Surjective g := by
    intro y
    have hc : ContractingWith (1/2 : ℝ≥0) (fun x => y - u x) := by
      refine ⟨by norm_num,LipschitzWith.of_dist_le_mul ?_⟩
      intro x z
      rw [dist_eq_norm,dist_eq_norm,sub_sub_sub_cancel_left,norm_sub_rev]
      simpa using hl x z
    refine ⟨hc.fixedPoint,?_⟩
    have he : y - u hc.fixedPoint = hc.fixedPoint := hc.fixedPoint_isFixedPt
    exact (sub_eq_iff_eq_add.mp he).symm
  let e := Equiv.ofBijective g ⟨hi,hs⟩
  have hrev : LipschitzWith 2 e.symm := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have h := hlow (e.symm x) (e.symm y)
    rw [show g (e.symm x) = x from e.apply_symm_apply x,
      show g (e.symm y) = y from e.apply_symm_apply y] at h
    simpa using h
  exact ⟨⟨e,continuous_id.add hu.continuous,hrev.continuous⟩,rfl⟩

/-- The two pointwise inequalities needed by change of variables. -/
def distortion (a : ℝ) (L : Euc m →L[ℝ] Euc m) : Prop :=
  |L.det| ≤ a ∧ ‖L‖^2 ≤ a * |L.det|

theorem distortion_near {a : ℝ} (ha : 1 < a) (m : ℕ) :
    ∃ r : ℝ, 0 < r ∧ ∀ L : Euc m →L[ℝ] Euc m,
      ‖L - ContinuousLinearMap.id ℝ (Euc m)‖ < r → distortion a L := by
  let I := ContinuousLinearMap.id ℝ (Euc m)
  have hd : |I.det| = 1 := by
    change |LinearMap.det (LinearMap.id : Module.End ℝ (Euc m))| = 1
    simp
  have hn : ‖I‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    (fun z => by rw [one_mul]; exact le_rfl)
  have hc : Continuous (fun L : Euc m →L[ℝ] Euc m => |L.det|) :=
    ContinuousLinearMap.continuous_det.abs
  have h : ∀ᶠ L in 𝓝 I, distortion a L := by
    have hx : |I.det| < a := by rwa [hd]
    have hy : ‖I‖^2 < a * |I.det| := by
      rw [hd, mul_one]
      exact (pow_le_one₀ (norm_nonneg _) hn).trans_lt ha
    filter_upwards [(hc.tendsto I).eventually_lt_const hx,
      (continuous_norm.pow 2).continuousAt.eventually_lt
        (continuous_const.mul hc).continuousAt hy] with L hl hl'
    exact ⟨hl.le,hl'.le⟩
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp h
  exact ⟨r,hr,fun L hL => hs (Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact hL))⟩

/-- A smooth outward map covering the closure, with uniform control
of the change in mass and energy on the entire ambient space. -/
theorem enlarge (hx : Smooth X) {a : ℝ} (ha : 1 < a) :
    ∃ e : Euc m ≃ₜ Euc m, ContDiff ℝ ∞ e ∧ closure X ⊆ e '' X ∧
      ∀ z, distortion a (fderiv ℝ e z) := by
  obtain ⟨f,hf⟩ := hx.2.2
  obtain ⟨V,hv,hc,hn⟩ := outward_field hx.1.2.1 hf
  obtain ⟨δ,hδ,hd⟩ := outside hx.1.1 hf hv.continuous hc hn
  obtain ⟨r,hr,hr'⟩ := distortion_near ha m
  obtain ⟨C,hC⟩ := (hc.fderiv ℝ).exists_bound_of_continuousOn
    (hv.continuous_fderiv (by simp)).continuousOn
  have bound (z) : ‖fderiv ℝ V z‖ ≤ |C| := by
    by_cases hz : z ∈ tsupport (fderiv ℝ V)
    · exact (hC z hz).trans (le_abs_self C)
    have hzero : fderiv ℝ V z = 0 := (notMem_tsupport_iff_eventuallyEq.mp hz).eq_of_nhds
    rw [hzero,norm_zero]
    exact abs_nonneg _
  obtain ⟨t,ht,ht'⟩ := exists_between (by positivity :
    (0:ℝ) < min δ (min r (1/2) / (|C| + 1)))
  obtain ⟨htδ,htC⟩ := lt_min_iff.mp ht'
  have htB : t * |C| < min r (1/2) := (mul_lt_mul_of_pos_left
    (lt_add_one |C|) ht).trans ((lt_div_iff₀ (by positivity)).mp htC)
  let u := fun z => t • V z
  have hu : ContDiff ℝ ∞ u := by unfold u; fun_prop
  have hdu (z) : ‖fderiv ℝ u z‖ < min r (1/2) := by
    have he : fderiv ℝ u z = t • fderiv ℝ V z :=
      ((hv.differentiable (by simp) z).hasFDerivAt.const_smul t).fderiv
    rw [he,norm_smul,Real.norm_of_nonneg ht.le]
    exact (mul_le_mul_of_nonneg_left (bound z) ht.le).trans_lt htB
  obtain ⟨e,he⟩ := small_homeomorph (hu.differentiable (by simp))
    (fun z => ((hdu z).trans_le (min_le_right _ _)).le)
  refine ⟨e,by rw [he]; exact contDiff_id.add hu,?_,?_⟩
  · intro x hx'
    refine ⟨e.symm x,hd t ⟨ht,htδ⟩ _ ?_,e.apply_symm_apply x⟩
    change e.symm x + u (e.symm x) ∈ closure X
    rw [← congrFun he (e.symm x),e.apply_symm_apply]
    exact hx'
  · intro z
    apply hr'
    rw [he]
    change ‖fderiv ℝ (fun w => id w + u w) z - _‖ < r
    rw [fderiv_fun_add differentiableAt_id (hu.differentiable (by simp) z),fderiv_id,
      add_sub_cancel_left]
    exact (hdu z).trans_le (min_le_left _ _)

end OuterMotion
end Stacks.Boxes
