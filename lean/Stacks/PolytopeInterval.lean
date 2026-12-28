-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.PolytopeProfiles
public import Stacks.PolytopeSlab

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Drum
open scoped Pointwise RealInnerProductSpace

namespace Stacks.Polytope

/-! ### The transverse interval bound from the variational definition -/

open Real

/-- A ground state transform on one grid interval. We keep a strict frequency
margin so that the logarithmic derivative is regular at both endpoints. -/
theorem grid_interval {f v : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (v x) x)
    (hv : Continuous v) {a b q : ℝ} (hab : a ≤ b) (hq : 0 < q)
    (hwidth : q * (b-a) < π) (ha : f a = 0) (hb : f b = 0) :
    (∫ x in a..b, q^2 * f x^2 - v x^2) ≤ 0 := by
  let θ := fun x : ℝ => q * (x - (a+b)/2)
  let w := fun x => q * Real.tan (θ x)
  have hw (x) (hx : x ∈ uIcc a b) : HasDerivAt w (q^2 + w x^2) x := by
    rw [uIcc_of_le hab] at hx
    have hcos : Real.cos (θ x) ≠ 0 := by
      apply (Real.cos_pos_of_mem_Ioo _).ne'
      unfold θ
      constructor <;> nlinarith [mul_le_mul_of_nonneg_left hx.1 hq.le,
        mul_le_mul_of_nonneg_left hx.2 hq.le]
    have ht : HasDerivAt θ (q * 1) x :=
      ((hasDerivAt_id' x).sub_const ((a+b)/2)).const_mul q
    have hd := ((Real.hasDerivAt_tan hcos).comp x ht).const_mul q
    rw [← Real.inv_one_add_tan_sq hcos, one_div, inv_inv] at hd
    convert hd using 1
    · rfl
    unfold w
    ring
  let G := fun x => (q^2 + w x^2) * f x^2 + w x * (2 * f x * v x)
  have hder (x) (hx : x ∈ uIcc a b) :
      HasDerivAt (fun t => w t * f t^2) (G x) x := by
    simpa [G] using (hw x hx).fun_mul ((hf x).fun_pow 2)
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have hwc : ContinuousOn w (uIcc a b) :=
    fun x hx => (hw x hx).continuousAt.continuousWithinAt
  have hi : IntervalIntegrable G volume a b := by
    apply ContinuousOn.intervalIntegrable
    unfold G
    fun_prop
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hi
  simp only [ha,hb, ne_eq, OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,sub_zero] at he
  refine le_trans (intervalIntegral.integral_mono_on hab ?_ hi ?_) he.le
  · exact (show Continuous (fun x => q^2 * f x^2 - v x^2) by fun_prop).intervalIntegrable _ _
  intro x _
  unfold G
  linarith [sq_nonneg (v x + w x * f x)]

theorem grid_inequality {f v : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (v x) x)
    (hv : Continuous v) (a : ℝ) {h q : ℝ} (hh : 0 < h) (hq : 0 < q)
    (hwidth : q*h < π) (n : ℕ) (hz : ∀ j : ℕ, j ≤ n → f (a+j*h) = 0) :
    (∫ x in a..(a+n*h), q^2 * f x^2 - v x^2) ≤ 0 := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have hi := (show Continuous (fun x => q^2 * f x^2 - v x^2) by fun_prop).intervalIntegrable
    (μ := volume)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi a (a+n*h)) (hi _ _)]
    refine add_nonpos (ih fun j hj => hz j (by omega)) (grid_interval hf hv ?_ hq ?_
      (hz n (by omega)) (hz _ le_rfl))
    · push_cast
      linarith
    · push_cast
      linarith

/-- The coordinate isometry is also volume preserving. -/
def axis : ℝ ≃ₗᵢ[ℝ] Euc 1 where
  toFun := fun x => WithLp.toLp 2 (fun _ => x)
  invFun := fun x => x 0
  left_inv := fun _ => rfl
  right_inv := by intro x; ext i; fin_cases i; rfl
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl
  norm_map' := by
    intro x
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [EuclideanSpace.real_norm_sq_eq]
    rfl

theorem axis_one : axis 1 = EuclideanSpace.single 0 1 := by
  ext i
  fin_cases i
  simp [axis]
  rfl

theorem axis_embedding : MeasurableEmbedding axis := axis.toHomeomorph.measurableEmbedding

theorem axis_interval {U : Set (Euc 1)} (hne : U.Nonempty) (ho : IsOpen U)
    (hbd : Bornology.IsBounded U) (hc : Convex ℝ U) :
    ∃ a b : ℝ, a < b ∧ axis ⁻¹' U = Ioo a b ∧ vol U = b-a := by
  let S := axis ⁻¹' U
  have hn : S.Nonempty := hne.preimage axis.surjective
  have hop : IsOpen S := ho.preimage axis.continuous
  have hcv : Convex ℝ S := hc.linear_preimage axis.toLinearEquiv.toLinearMap
  obtain ⟨r,hr⟩ := (Metric.isBounded_iff_subset_ball (0 : Euc 1)).mp hbd
  have hl : BddBelow S := by
    refine ⟨-r, fun x hx => ?_⟩
    have h := hr (show axis x ∈ U from hx)
    rw [Metric.mem_ball,dist_zero_right,axis.norm_map,Real.norm_eq_abs] at h
    exact (abs_lt.mp h).1.le
  have hu : BddAbove S := by
    refine ⟨r, fun x hx => ?_⟩
    have h := hr (show axis x ∈ U from hx)
    rw [Metric.mem_ball,dist_zero_right,axis.norm_map,Real.norm_eq_abs] at h
    exact (abs_lt.mp h).2.le
  have he : S = Ioo (sInf S) (sSup S) := by
    refine Subset.antisymm ?_ ((hcv.isConnected hn).Ioo_csInf_csSup_subset hl hu)
    intro x hx
    obtain ⟨l,r,hx',hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hop.mem_nhds hx)
    obtain ⟨u,hl',hx₁⟩ := exists_between hx'.1
    obtain ⟨v,hx₂,hr'⟩ := exists_between hx'.2
    exact ⟨(csInf_le hl (hs ⟨hl',hx₁.trans hx'.2⟩)).trans_lt hx₁,
      hx₂.trans_le (le_csSup hu (hs ⟨hx'.1.trans hx₂,hr'⟩))⟩
  have hab := Set.nonempty_Ioo.mp (he ▸ hn : (Ioo (sInf S) (sSup S)).Nonempty)
  refine ⟨_,_,hab,he,?_⟩
  unfold vol
  rw [← axis.measurePreserving.measure_preimage ho.measurableSet.nullMeasurableSet,
    show axis ⁻¹' U = _ from he, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)]


/-- A trial space of dimension j+1 has a nonzero function vanishing at all j
interior grid nodes. -/
theorem grid_kernel {j : ℕ} {V : Submodule ℝ (Euc 1 → ℝ)}
    (hV : Module.finrank ℝ V = j+1) (a h : ℝ) :
    ∃ u ∈ V, u ≠ 0 ∧ ∀ i : ℕ, i < j → u (axis (a + (i+1 : ℝ)*h)) = 0 := by
  have : Module.Finite ℝ V := Module.finite_of_finrank_eq_succ hV
  let L : V →ₗ[ℝ] (Fin j → ℝ) :=
    { toFun := fun u i => (u : Euc 1 → ℝ) (axis (a + (i.val+1 : ℝ)*h))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hn : LinearMap.ker L ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simp [hV])
  obtain ⟨u,hu,hnz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  refine ⟨u, u.property,fun h => hnz (Subtype.ext h), fun i hi => ?_⟩
  exact congrFun (LinearMap.mem_ker.mp hu) ⟨i,hi⟩

theorem grid_energy {U : Set (Euc 1)} {a b q : ℝ} (hab : a < b)
    (hU : axis ⁻¹' U = Ioo a b) (hq : 0 < q) {j : ℕ}
    (hw : q * ((b-a) / ((j : ℝ)+1)) < π)
    {u : Euc 1 → ℝ} (hu : u ∈ testFunctions U)
    (hz : ∀ i : ℕ, i < j → u (axis (a + (i+1 : ℝ)*((b-a)/((j : ℝ)+1)))) = 0) :
    q^2 * mass u ≤ energy u := by
  let h := (b-a) / ((j : ℝ)+1)
  have hh : 0 < h := div_pos (sub_pos.mpr hab) (by positivity)
  have hend : a + ((j+1 : ℕ) : ℝ) * h = b := by
    unfold h
    rw [Nat.cast_add, Nat.cast_one,mul_div_cancel₀ _ (by positivity)]
    ring
  let f := u ∘ axis
  let v := fun x => pd 0 u (axis x)
  have hf : ∀ x, HasDerivAt f (v x) x := by
    intro x
    have ha : HasDerivAt axis (EuclideanSpace.single 0 1) x := by
      rw [← axis_one]
      exact axis.hasFDerivAt.hasDerivAt
    exact (hu.1.differentiable (by simp) (axis x)).hasFDerivAt.comp_hasDerivAt x ha
  have hv : Continuous v := ((hu.1.continuous_fderiv (by simp)).clm_apply
    (continuous_const (y := EuclideanSpace.single 0 1))).comp axis.continuous
  have hzero (x : ℝ) (hx : x ∉ Ioo a b) : f x = 0 := by
    rw [← hU] at hx
    exact by_contra fun hn => hx (hu.2.2 (subset_tsupport u hn))
  have hnodes (i : ℕ) (hi : i ≤ j+1) : f (a+i*h) = 0 := by
    by_cases he : i = j+1
    · rw [he,hend]
      exact hzero b (by simp)
    cases i with
    | zero => simpa using hzero a (by simp)
    | succ i =>
      rw [Nat.cast_succ]
      exact hz i (by omega)
  have he := grid_inequality hf hv a hh hq hw (j+1) hnodes
  have hc : Continuous f := hu.1.continuous.comp axis.continuous
  have hi : Continuous (fun x => q^2 * f x ^ 2) := by fun_prop
  rw [hend, intervalIntegral.integral_sub (hi.intervalIntegrable _ _)
    ((show Continuous (fun x => v x ^ 2) from hv.pow 2).intervalIntegrable _ _),intervalIntegral.integral_const_mul,
    sub_nonpos,intervalIntegral.integral_of_le hab.le,intervalIntegral.integral_of_le hab.le,
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => show f x ^ 2 = 0 by rw [hzero x (fun h => hx (Ioo_subset_Ioc_self h))]; norm_num)]
    at he
  have hm : (∫ x, f x ^ 2) = mass u :=
    axis.measurePreserving.integral_comp axis_embedding (fun x => u x ^ 2)
  have hgrad : (fun x => v x ^ 2) = gradSq u ∘ axis := by
    ext x
    simp [gradSq,v]
  rw [hm,hgrad] at he
  refine he.trans (le_trans (setIntegral_le_integral ?_ ?_) ?_)
  · exact (axis.measurePreserving.integrable_comp_emb axis_embedding).mpr (gradSq_integrable hu)
  · refine Eventually.of_forall fun x => ?_
    change 0 ≤ ∑ i : Fin 1, (pd i u (axis x))^2
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact axis.measurePreserving.integral_comp axis_embedding (gradSq u) |>.le

theorem c_one : c 1 = 1 / π := by
  have he : axis ⁻¹' Metric.ball (0 : Euc 1) 1 = Metric.ball (0 : ℝ) 1 := by
    ext
    simp only [mem_preimage,Metric.mem_ball,dist_zero_right,axis.norm_map]
  unfold c unitBallVol
  rw [← axis.measurePreserving.measure_preimage Metric.isOpen_ball.measurableSet.nullMeasurableSet,
    he,Real.volume_ball,ENNReal.toReal_ofReal (by norm_num)]
  field_simp


/-- Sharp interval count, with the closed energy convention. -/
theorem interval_bound : SectionBound 1 := by
  intro U hne ho hbd hc E hE
  obtain ⟨a,b,hab,hU,hvol⟩ := axis_interval hne ho hbd hc
  let S := {i | dirichletEig0 U i ≤ E}
  rw [dirichletCount,ite_eq_right hne.ne_empty,c_one,hvol,pow_one]
  have hlen := sub_pos.mpr hab
  have hs := Real.sqrt_pos.mpr hE
  change (S.ncard : ℝ) ≤ _
  by_contra! h
  have hn : 0 < S.ncard := by exact_mod_cast (show (0 : ℝ) < S.ncard from
    lt_trans (by positivity) h)
  have hf : S.Finite := by
    by_contra hi
    exact hn.ne' (Set.Infinite.ncard hi)
  obtain ⟨j,hj,hmax⟩ := S.exists_max_image id hf ((Set.ncard_pos hf).mp hn)
  have hcard : S.ncard ≤ j + 1 := by
    rw [← Set.ncard_Iio_nat (j+1)]
    exact Set.ncard_le_ncard (fun i hi => Nat.lt_succ_of_le (hmax i hi))
  have hlt : Real.sqrt E < π * ((j : ℝ)+1) / (b-a) := by
    rw [lt_div_iff₀ hlen]
    have h' : 1 / π * (b-a) * Real.sqrt E < (j : ℝ)+1 :=
      h.trans_le (by exact_mod_cast hcard)
    field_simp at h'
    linarith
  obtain ⟨q,hq,hq'⟩ := exists_between hlt
  have hq0 := hs.trans hq
  have hwidth : q * ((b-a)/((j : ℝ)+1)) < π := by
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    exact (lt_div_iff₀ hlen).mp hq'
  have he : q^2 ≤ dirichletEig0 U j := by
    apply le_csInf (trialBounds_nonempty hE.le hf j)
    rintro z ⟨V,hV,hj',henergy⟩
    obtain ⟨u,hu,hu',hz⟩ := grid_kernel hj' a ((b-a)/((j : ℝ)+1))
    exact le_of_mul_le_mul_right ((grid_energy hab hU hq0 hwidth (hV hu) hz).trans
      (henergy u hu)) (mass_pos (hV hu) hu')
  have he' : E < q^2 := by
    simpa only [Real.sq_sqrt hE.le] using (sq_lt_sq₀ hs.le hq0.le).mpr hq
  exact he'.not_ge (he.trans hj)

end Stacks.Polytope
end
