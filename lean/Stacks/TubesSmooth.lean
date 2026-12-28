-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.TubesGeometry

@[expose] public section

noncomputable section
namespace Stacks.Tubes

open Drum MeasureTheory Set Stretch
open scoped ContDiff ENNReal RealInnerProductSpace

variable {d m : ℕ}

variable {ι : Type} {K W : Set (Euc d)}

/-- Finite collection of separating half-spaces between the compact inner set
and the frontier of the ambient open set. Normalize the slack on K to one. -/
theorem barriers (hK : IsCompact K) (hc : Convex ℝ K) (hw : IsBoundedPosOpen W)
    (hkw : K ⊆ W) :
    ∃ (s : Finset (frontier W)) (f : frontier W → Euc d →L[ℝ] ℝ) (b : frontier W → ℝ),
      (∀ x ∈ K, ∀ i ∈ s, f i x - b i ≤ -1) ∧
      ∀ x ∈ frontier W, ∃ i ∈ s, b i < f i x := by
  have sep (i : frontier W) : ∃ (f : Euc d →L[ℝ] ℝ) (b : ℝ),
      (∀ y ∈ K, f y - b ≤ -1) ∧ b < f i := by
    have hn : i.val ∉ K := fun hi => i.property.2 (hw.1.interior_eq.symm ▸ hkw hi)
    obtain ⟨g, u, v, hu, huv, hv⟩ := geometric_hahn_banach_compact_closed hc hK
      (convex_singleton i.val) isClosed_singleton (disjoint_singleton_right.mpr hn)
    have hp := sub_pos.mpr huv
    refine ⟨(v-u)⁻¹ • g, (v-u)⁻¹ * v, ?_, ?_⟩
    · intro y hy
      change (v-u)⁻¹ * g y - (v-u)⁻¹ * v ≤ -1
      rw [← mul_sub, inv_mul_le_iff₀ hp]
      linarith [hu y hy]
    · exact mul_lt_mul_of_pos_left (hv _ (mem_singleton _)) (inv_pos.mpr hp)
  choose f b hf hf' using sep
  have hb : IsCompact (frontier W) :=
    hw.2.1.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨s, hs⟩ := hb.elim_finite_subcover (fun i => {x | b i < f i x})
    (fun i => isOpen_lt continuous_const (f i).continuous)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩, hf' ⟨x,hx⟩⟩)
  refine ⟨s, f, b, fun x hx i _ => hf i x hx, fun x hx => ?_⟩
  obtain ⟨i, hi, h⟩ := mem_iUnion₂.mp (hs hx)
  exact ⟨i, hi, h⟩

/-- The sublevel at one is the negative sublevel of the corresponding
log-sum-exp. Working directly with exponentials avoids a logarithm. -/
def barrier (s : Finset ι) (f : ι → Euc d →L[ℝ] ℝ) (b : ι → ℝ) (x : Euc d) : ℝ :=
  ∑ i ∈ s, Real.exp (f i x - b i)

theorem barrier_smooth (s : Finset ι) (f : ι → Euc d →L[ℝ] ℝ) (b : ι → ℝ) :
    ContDiff ℝ ∞ (barrier s f b) := by
  unfold barrier
  fun_prop

theorem barrier_convex (s : Finset ι) (f : ι → Euc d →L[ℝ] ℝ) (b : ι → ℝ) :
    ConvexOn ℝ univ (barrier s f b) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a c ha hc hac
  simp only [barrier, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := convexOn_exp.2 (mem_univ (f i x - b i)) (mem_univ (f i y - b i)) ha hc hac
  rw [map_add, map_smul, map_smul, show a • f i x + c • f i y - b i =
    a • (f i x - b i) + c • (f i y - b i) by
      simp only [smul_eq_mul]
      linear_combination b i * hac]
  exact h

/-- A stationary point minimizes the exponential sum globally. -/
theorem barrier_min (s : Finset ι) (f : ι → Euc d →L[ℝ] ℝ) (b : ι → ℝ)
    (x : Euc d) (hx : fderiv ℝ (barrier s f b) x = 0) (y : Euc d) :
    barrier s f b x ≤ barrier s f b y := by
  have h : HasFDerivAt (barrier s f b)
      (∑ i ∈ s, Real.exp (f i x - b i) • f i) x := by
    unfold barrier
    exact HasFDerivAt.fun_sum fun i _ => ((f i).hasFDerivAt.sub_const (b i)).exp
  have he := congrArg (ContinuousLinearMap.apply ℝ ℝ (y - x)) (h.fderiv.symm.trans hx)
  rw [map_sum, map_zero] at he
  simp only [map_smul, ContinuousLinearMap.apply_apply, smul_eq_mul] at he
  simp only [map_sub] at he
  rw [← add_zero (barrier s f b x), ← he]
  unfold barrier
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (f i y - f i x))
    (Real.exp_pos (f i x - b i)).le
  rw [← Real.exp_add, show f i x - b i + (f i y - f i x) = f i y - b i by ring] at hh
  linarith

theorem barrier_inside (s : Finset ι) (f : ι → Euc d →L[ℝ] ℝ) (b : ι → ℝ)
    (x : Euc d) (hx : ∀ i ∈ s, f i x - b i ≤ -1) :
    let t := (s.card : ℝ) + 1
    barrier s (fun i => t • f i) (fun i => t * b i) x < 1 := by
  intro t
  have ht : 0 < t := by unfold t; positivity
  calc
    _ ≤ ∑ _i ∈ s, Real.exp (-t) := by
      refine Finset.sum_le_sum fun i hi => Real.exp_le_exp.mpr ?_
      change t * f i x - t * b i ≤ -t
      linarith [mul_le_mul_of_nonneg_left (hx i hi) ht.le]
    _ = s.card / Real.exp t := by simp [Real.exp_neg, div_eq_mul_inv]
    _ < 1 := by
      rw [div_lt_iff₀ (Real.exp_pos _)]
      have he := Real.add_one_le_exp t
      unfold t at *
      linarith

theorem barrier_outside (s : Finset ι) (f : ι → Euc d →L[ℝ] ℝ) (b : ι → ℝ)
    (x : Euc d) (hx : ∃ i ∈ s, b i < f i x) :
    let t := (s.card : ℝ) + 1
    1 ≤ barrier s (fun i => t • f i) (fun i => t * b i) x := by
  intro t
  obtain ⟨i, hi, hx⟩ := hx
  have ht : 0 < t := by unfold t; positivity
  unfold barrier
  refine le_trans ?_ (Finset.single_le_sum (f := fun j =>
    Real.exp ((t • f j) x - t * b j)) (fun j _ => (Real.exp_pos _).le) hi)
  exact Real.one_le_exp_iff.mpr (sub_nonneg.mpr (mul_le_mul_of_nonneg_left hx.le ht.le))

/-- A connected subset meeting the open set and avoiding its frontier stays inside. -/
theorem stays_inside {V : Set (Euc d)} (hc : Convex ℝ V) (ho : IsOpen W)
    (hn : (V ∩ W).Nonempty) (hf : ∀ x ∈ frontier W, x ∉ V) : V ⊆ W := by
  have hu : V ⊆ W ∪ (closure W)ᶜ := by
    intro x hx
    by_cases h : x ∈ closure W
    · exact Or.inl (by_contra fun h' => hf x ⟨h, fun hi => h' (interior_subset hi)⟩ hx)
    · exact Or.inr h
  intro x hx
  by_contra he
  obtain ⟨z, _, hz, hz'⟩ := hc.isPreconnected _ _ ho isClosed_closure.isOpen_compl
    hu hn ⟨x, hx, (hu hx).resolve_left he⟩
  exact hz' (subset_closure hz)

/-- Smooth convex interpolation, valid for any nonempty compact convex subset
of a bounded open set. No strict convexity of the boundary is required. -/
theorem interpolate (hK : IsCompact K) (hc : Convex ℝ K) (hn : K.Nonempty)
    (hw : IsBoundedPosOpen W) (hkw : K ⊆ W) :
    ∃ V, Smooth V ∧ Convex ℝ V ∧ K ⊆ V ∧ V ⊆ W := by
  obtain ⟨s, f, b, hi, ho⟩ := barriers hK hc hw hkw
  let t := (s.card : ℝ) + 1
  let F := barrier s (fun i => t • f i) (fun i => t * b i)
  let V := {x | F x < 1}
  have hs : ContDiff ℝ ∞ F := barrier_smooth _ _ _
  have hop : IsOpen V := isOpen_lt hs.continuous continuous_const
  have hcv : Convex ℝ V := by
    have h : ConvexOn ℝ univ F := barrier_convex _ _ _
    simpa [V] using h.convex_lt 1
  have hin : K ⊆ V := fun x hx => barrier_inside s f b x (hi x hx)
  obtain ⟨a, ha⟩ := hn
  have hout : V ⊆ W := stays_inside hcv hw.1 ⟨a, hin ha, hkw ha⟩
    (fun x hx => (barrier_outside s f b x (ho x hx)).not_gt)
  have hb := hw.2.1.subset hout
  refine ⟨V, ⟨⟨hop, hb, hop.measure_pos volume ⟨a, hin ha⟩⟩,
    hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure,
    fun x => 1 - F x, contDiff_const.sub hs, ?_, ?_⟩, hcv, hin, hout⟩
  · ext x
    exact sub_pos.symm
  · intro x hx he
    rw [fderiv_const_sub, neg_eq_zero] at he
    have hm : F x ≤ F a := barrier_min _ _ _ x he a
    exact hx.2 (hop.interior_eq.symm ▸ (show x ∈ V from hm.trans_lt (hin ha)))

theorem shrink_compact_inside {U : Set (Euc m)} (hu : IsBoundedPosOpen U)
    (hc : Convex ℝ U) {a : Euc m} (ha : a ∈ U) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    IsCompact (shrink a r (closure U)) ∧ Convex ℝ (shrink a r (closure U)) ∧
      shrink a r (closure U) ⊆ U := by
  refine ⟨hu.2.1.isCompact_closure.image (by fun_prop), ?_, ?_⟩
  · have he : (fun x : Euc m => a + r • (x - a)) = AffineMap.homothety a r := by
      ext x
      simp [AffineMap.homothety_apply, add_comm]
    rw [shrink, he]
    exact hc.closure.affine_image _
  · rintro _ ⟨x,hx,rfl⟩
    have ha' : a ∈ interior U := hu.1.interior_eq.symm ▸ ha
    have hi := hc.combo_interior_closure_mem_interior ha' hx
      (sub_pos.mpr hr.2) hr.1.le (sub_add_cancel 1 r)
    change a + r • (x - a) ∈ U
    rw [show a + r • (x - a) = (1-r) • a + r • x by rw [sub_smul, one_smul, smul_sub]; abel]
    exact interior_subset hi

/-- Use the closed contracted base and closed contracted height interval as
the compact set in the interpolation theorem. -/
theorem smooth (hd : 2 ≤ d) {U : Set (Euc (d-1))} (hu : IsBoundedPosOpen U)
    (hc : Convex ℝ U) {a : Euc (d-1)} (ha : a ∈ U) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    ∃ V, Smooth V ∧ Convex ℝ V ∧ tube (join hd) (shrink a r U) r ⊆ V ∧
      V ⊆ tube (join hd) U 1 := by
  obtain ⟨hk, hcv, hin⟩ := shrink_compact_inside hu hc ha hr
  let K := join hd '' (shrink a r (closure U) ×ˢ Icc (-r) r)
  have hK : IsCompact K := (hk.prod isCompact_Icc).image (join hd).continuous
  have hcK : Convex ℝ K :=
    (hcv.prod (convex_Icc _ _)).linear_image (join hd).toLinearEquiv.toLinearMap
  have hn : K.Nonempty := ((show (shrink a r (closure U)).Nonempty from
    (show (closure U).Nonempty from ⟨a, subset_closure ha⟩).image _).prod
      (nonempty_Icc.mpr (neg_le_self hr.1.le))).image _
  have hkw : K ⊆ tube (join hd) U 1 := image_mono (prod_mono hin
    (Icc_subset_Ioo (neg_lt_neg hr.2) hr.2))
  obtain ⟨V,hv,hcv',hi,ho⟩ := interpolate hK hcK hn (tube_good hd hu one_pos) hkw
  exact ⟨V, hv, hcv', (image_mono (prod_mono (image_mono subset_closure)
    Ioo_subset_Icc_self)).trans hi, ho⟩

end Stacks.Tubes
end
