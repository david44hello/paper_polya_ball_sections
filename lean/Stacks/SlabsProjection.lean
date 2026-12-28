-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.SlabsDiameter

@[expose] public section

noncomputable section
namespace Stacks.Slabs

open Drum MeasureTheory Filter Set Topology Stacks.Stretch
open scoped ContDiff ENNReal RealInnerProductSpace

variable {d : ℕ}

/-! Each occupied line in a bounded open set has two distinct extreme
boundary points. Separate them by whether a point of the open set lies
strictly below, so the two projected copies are counted disjointly. -/

variable (F : Chart d) {S : Set (Euc (d+1))}

def above (F : Chart d) (S : Set (Euc (d+1))) : Set (Euc (d+1)) :=
  {z | ∃ t, t < height F z ∧ join F (base F z, t) ∈ S}

theorem above_open (hs : IsOpen S) : IsOpen (above F S) := by
  have hh : Continuous (height F) :=
    ((WithLp.prod_continuous_ofLp 2 (Euc d) ℝ).comp F.symm.continuous).snd
  apply isOpen_iff_mem_nhds.mpr
  rintro z ⟨t,ht,hz⟩
  have hcont : Continuous (fun y => join F (base F y,t)) :=
    (join_continuous F).comp ((base_lipschitz F).continuous.prodMk continuous_const)
  filter_upwards [hh.continuousAt (Ioi_mem_nhds ht), hcont.continuousAt (hs.mem_nhds hz)]
    with y hy hy'
  exact ⟨t,hy,hy'⟩

theorem fiber_strict (hs : IsOpen S) (hb : Bornology.IsBounded S) {x : Euc d}
    {t : ℝ} (ht : t ∈ fiber F S x) :
    sInf (fiber F S x) < t ∧ t < sSup (fiber F S x) := by
  have ho : IsOpen (fiber F S x) :=
    hs.preimage ((join_continuous F).comp (continuous_const.prodMk continuous_id))
  obtain ⟨a,b,⟨ha,hb'⟩,h⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds ht)
  obtain ⟨s,has,hst⟩ := exists_between ha
  obtain ⟨u,htu,hub⟩ := exists_between hb'
  have hbd := fiber_bounded F hb x
  exact ⟨(csInf_le hbd.bddBelow (h ⟨has,hst.trans hb'⟩)).trans_lt hst,
    htu.trans_le (le_csSup hbd.bddAbove (h ⟨ha.trans htu,hub⟩))⟩

theorem frontier_of_fiber (hs : IsOpen S) {x : Euc d} {t : ℝ}
    (hc : t ∈ closure (fiber F S x)) (ht : t ∉ fiber F S x) :
    join F (x,t) ∈ frontier S := by
  rw [hs.frontier_eq]
  exact ⟨closure_minimal (s := fiber F S x)
    (t := (fun u => join F (x,u)) ⁻¹' closure S) (fun _ h => subset_closure h)
    (isClosed_closure.preimage ((join_continuous F).comp (continuous_const.prodMk continuous_id)))
    hc, ht⟩

theorem two_projections (hs : IsOpen S) (hb : Bornology.IsBounded S) :
    base F '' S ⊆ base F '' (frontier S ∩ above F S) ∧
    base F '' S ⊆ base F '' (frontier S \ above F S) := by
  have step {x : Euc d} (hx : x ∈ base F '' S) :
      x ∈ base F '' (frontier S ∩ above F S) ∧ x ∈ base F '' (frontier S \ above F S) := by
    obtain ⟨z,hz,rfl⟩ := hx
    let x := base F z
    let L := fiber F S x
    have h : height F z ∈ L := by
      change join F (base F z, height F z) ∈ S
      rwa [join_base_height]
    have hn : L.Nonempty := ⟨_,h⟩
    have hbd := fiber_bounded F hb x
    have hu : join F (x, sSup L) ∈ frontier S :=
      frontier_of_fiber F hs (csSup_mem_closure hn hbd.bddAbove)
        (fun ht => (lt_irrefl _ (fiber_strict F hs hb ht).2))
    have hl : join F (x, sInf L) ∈ frontier S :=
      frontier_of_fiber F hs (csInf_mem_closure hn hbd.bddBelow)
        (fun ht => (lt_irrefl _ (fiber_strict F hs hb ht).1))
    refine ⟨⟨_, ⟨hu, ?_⟩, base_join F x _⟩, ⟨_, ⟨hl, ?_⟩, base_join F x _⟩⟩
    · refine ⟨height F z, ?_⟩
      rw [height_join, base_join]
      exact ⟨(fiber_strict F hs hb h).2, h⟩
    · rintro ⟨t, ht, ht'⟩
      rw [height_join] at ht
      rw [base_join] at ht'
      exact ht.not_ge (csInf_le hbd.bddBelow ht')
  exact ⟨fun _ h => (step h).1, fun _ h => (step h).2⟩

theorem projection_le (hd : 0 < d) {B : Set (Euc (d+1))}
    (h : base F '' S ⊆ base F '' B) :
    volume (base F '' S) ≤ factor d * μH[(d : ℝ)] B := by
  refine (measure_mono h).trans ((volume_le_hausdorff hd _).trans ?_)
  apply mul_le_mul_right
  simpa using (base_lipschitz F).hausdorffMeasure_image_le
    (show 0 ≤ (d : ℝ) by positivity) B

theorem double_projection (hd : 0 < d) (hs : IsOpen S) (hb : Bornology.IsBounded S) :
    2 * volume (base F '' S) ≤ factor d * μH[(d : ℝ)] (frontier S) := by
  obtain ⟨h₁,h₂⟩ := two_projections F hs hb
  have h := add_le_add (projection_le F hd h₁) (projection_le F hd h₂)
  rwa [← two_mul, ← mul_add, measure_inter_add_sdiff _ (above_open F hs).measurableSet] at h

/-- The containing cylinder has base the actual projection of the open set. -/
theorem cylinder (hs : IsOpen S) {W : ℝ} (hw : 0 < W)
    (h : ∀ z ∈ S, |height F z| ≤ W) :
    volume S ≤ ENNReal.ofReal W * (2 * volume (base F '' S)) := by
  have sub : join F ⁻¹' S ⊆ (base F '' S) ×ˢ Icc (-W) W := by
    rintro ⟨x,t⟩ hx
    have hz : join F (x,t) ∈ S := hx
    refine ⟨⟨_, hz, base_join F x t⟩, ?_⟩
    simpa only [height_join, abs_le, mem_Icc] using h _ hz
  rw [← (join_preserving F).measure_preimage hs.measurableSet.nullMeasurableSet]
  change (volume.prod volume) (join F ⁻¹' S) ≤ _
  refine (measure_mono sub).trans_eq ?_
  rw [Measure.prod_prod, Real.volume_Icc, sub_neg_eq_add, ENNReal.ofReal_add hw.le hw.le,
    ← two_mul]
  ac_rfl

theorem directional_volume (hd : 0 < d) (hs : IsOpen S) (hb : Bornology.IsBounded S)
    {e : Euc (d+1)} (he : ‖e‖ = 1) {W : ℝ} (hw : 0 < W)
    (h : ∀ z ∈ S, |⟪e,z⟫| ≤ W) :
    volume S ≤ ENNReal.ofReal W * (factor d * μH[(d : ℝ)] (frontier S)) := by
  obtain ⟨G,hG⟩ := chart_of_unit he
  exact (cylinder G hs hw (fun z hz => by rw [hG]; exact h z hz)).trans
    (mul_le_mul_right (double_projection G hd hs hb) _)

/-- The estimate with real area requires the finiteness of boundary
measure because the real conversion sends infinite measures to zero. -/
theorem directional_area_of_finite (hd : 0 < d) (hs : IsOpen S) (hb : Bornology.IsBounded S)
    (hf : μH[(d : ℝ)] (frontier S) < ⊤)
    {e : Euc (d+1)} (he : ‖e‖ = 1) {W : ℝ} (hw : 0 < W)
    (h : ∀ z ∈ S, |⟪e,z⟫| ≤ W) : vol S ≤ W * area S := by
  have hvol := directional_volume hd hs hb he hw h
  have hle := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top
      (show factor d ≠ ⊤ from ENNReal.ofReal_ne_top) hf.ne)) hvol
  have hu : 0 ≤ unitBallVol d := ENNReal.toReal_nonneg
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hw.le, ENNReal.toReal_mul,
    factor, ENNReal.toReal_ofReal (by positivity)] at hle
  exact hle

end Stacks.Slabs
end
