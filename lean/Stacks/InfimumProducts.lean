-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.InfimumAxes
public import Stacks.InfimumApprox
public import Stacks.InfimumDisjoint

@[expose] public section

noncomputable section
namespace Stacks.Infimum

open Drum MeasureTheory Filter Set Topology Stacks.Stretch
open scoped ENNReal ContDiff
open Classical

/-!
## Lower bounds for the prescribed scalar stretch

Separate variables on a product inside the stretched domain. A
finite maximum of patch heights can be integrated by removing the
tallest patch first and repeating on the remaining open set. The
longitudinal Weyl law applies to each resulting open piece.
-/

variable {d : ℕ} {F : Frame d} {U : Set (Euc d)} {k : ℝ}

def rectangle (F : Frame d) (X : Set (Euc F.m)) (O : Set (Euc F.p)) (r : ℝ) :=
  coords F.dim ⁻¹' (X ×ˢ dilateSet r O)

theorem rect_open {X : Set (Euc F.m)} {O : Set (Euc F.p)} (hx : IsOpen X) (ho : IsOpen O)
    (r : ℝ) : IsOpen (rectangle F X O r) :=
  (hx.prod (ho.preimage (show Continuous (fun y : Euc F.p => r⁻¹ • y) by fun_prop))).preimage
    (coords F.dim).continuous

theorem rect_good {X : Set (Euc F.m)} {O : Set (Euc F.p)} (hx : IsFiniteVolOpen X)
    (ho : IsFiniteVolOpen O) {r : ℝ} (hr : 0 < r) : IsFiniteVolOpen (rectangle F X O r) := by
  have h := dilate_open ho hr
  refine ⟨rect_open hx.1 ho.1 r, ?_⟩
  rw [rectangle, (coords_vol F.dim).measure_preimage
      (hx.1.measurableSet.prod h.1.measurableSet).nullMeasurableSet, Measure.volume_eq_prod,
      Measure.prod_prod]
  exact ⟨ENNReal.mul_pos hx.2.1.ne' h.2.1.ne', ENNReal.mul_lt_top hx.2.2 h.2.2⟩

theorem dim_ge (F : Frame d) : 2 ≤ d := by
  have := F.dim
  have := F.hm
  have := F.hp
  omega

theorem rect_count {X : Set (Euc F.m)} {O : Set (Euc F.p)}
    (hx : IsFiniteVolOpen X) (ho : IsFiniteVolOpen O) {r : ℝ} (hr : 0 < r) (k : ℝ) :
    let D : Stacks.Domain := ⟨F.m, F.hm, X, hx⟩
    count (rectangle F X O r) k / r^F.p =
      ∑ j ∈ D.active (k^2), (dirichletCount (dilateSet r O) (D.leftOver (k^2) j) : ℝ) / r^F.p := by
  intro D
  let A : Stacks.Domain := ⟨F.p, F.hp, dilateSet r O, dilate_open ho hr⟩
  let R : Stacks.Domain :=
    ⟨d, one_le_two.trans (dim_ge F), rectangle F X O r, rect_good hx ho hr⟩
  have hs : R.Splits D A := ⟨F.dim.symm, order F.dim, fun _ => Iff.rfl⟩
  rw [count, Separation.count (Regroup.splits_symm hs), Nat.cast_sum, Finset.sum_div]

theorem rect_limit {X : Set (Euc F.m)} {O : Set (Euc F.p)}
    (hx : IsOpen X) (hb : Bornology.IsBounded X)
    (ho : IsOpen O) (hb' : Bornology.IsBounded O) (k : ℝ) :
    Tendsto (fun r : ℝ => count (rectangle F X O r) k / r^F.p) atTop
      (𝓝 (sectionSum F.p X k * vol O)) := by
  rcases X.eq_empty_or_nonempty with rfl | hn
  · simp [rectangle, count, dirichletCount, sectionSum, rieszMean]
  rcases O.eq_empty_or_nonempty with rfl | hn'
  · simp [rectangle, dilateSet, vol, count, dirichletCount]
  have hx' : IsBoundedPosOpen X := ⟨hx, hb, hx.measure_pos _ hn⟩
  have ho' : IsFiniteVolOpen O := ⟨ho, ho.measure_pos _ hn', hb'.measure_lt_top⟩
  let D : Stacks.Domain := ⟨F.m, F.hm, X, hx'.isFiniteVolOpen⟩
  rw [sections_eq F.hp hx' (s := D.active (k^2)) (fun _ => D.mem_active.mpr),
    Finset.mul_sum, Finset.sum_mul]
  have ht (j) (hj : j ∈ D.active (k^2)) :
      Tendsto (fun r : ℝ => (dirichletCount (dilateSet r O) (D.leftOver (k^2) j) : ℝ) / r^F.p)
        atTop (𝓝 (c F.p * modes F.p X k j * vol O)) := by
    have he := (D.leftOver_bounds hj).1
    rw [modes, max_eq_left (show 0 ≤ k^2 - dirichletEig0 X j from he.le)]
    exact count_limit F.hp ho' he
  refine (tendsto_finsetSum _ ht).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  exact (rect_count (F := F) hx'.isFiniteVolOpen ho' hr k).symm

def strip (F : Frame d) (U : Set (Euc d)) (O : Set (Euc F.p)) (r : ℝ) :=
  {z : Euc d | ((coords F.dim z).1, r⁻¹ • (coords F.dim z).2) ∈ F.body U ∧
    r⁻¹ • (coords F.dim z).2 ∈ O}

theorem strip_univ (F : Frame d) (U : Set (Euc d)) {r : ℝ} (hr : 0 < r) :
    strip F U univ r = stretch F r hr '' U := by
  rw [ContinuousLinearEquiv.image_eq_preimage_symm]
  ext z
  simp only [strip, mem_ofPred_eq, mem_univ, and_true]
  rfl

theorem strip_open (hu : IsBoundedPosOpen U) {O : Set (Euc F.p)} (ho : IsOpen O) (r : ℝ) :
    IsOpen (strip F U O r) :=
  ((F.body_open hu).preimage (show Continuous
    (fun z => ((coords F.dim z).1, r⁻¹ • (coords F.dim z).2)) by fun_prop)).inter
    (ho.preimage (show Continuous (fun z => r⁻¹ • (coords F.dim z).2) by fun_prop))

theorem strip_bdd (hu : IsBoundedPosOpen U) (O : Set (Euc F.p)) {r : ℝ} (hr : 0 < r) :
    Bornology.IsBounded (strip F U O r) := by
  have hs : strip F U O r ⊆ strip F U univ r := fun _ h => ⟨h.1, trivial⟩
  rw [strip_univ _ _ hr] at hs
  exact (hu.2.1.isCompact_closure.image (stretch F r hr).continuous).isBounded.subset
    (hs.trans (image_mono subset_closure))

theorem strip_add (P : Patch F U) (hu : IsBoundedPosOpen U)
    {O : Set (Euc F.p)} (ho : IsOpen O) {r : ℝ} (hr : 0 < r) (k : ℝ) :
    count (rectangle F P.X (O ∩ P.base) r) k / r^F.p +
      count (strip F U (O \ Metric.closedBall P.y P.r) r) k / r^F.p ≤
      count (strip F U O r) k / r^F.p := by
  have hl : rectangle F P.X (O ∩ P.base) r ⊆ strip F U O r :=
    fun _ h => ⟨P.inside ⟨h.1, h.2.2⟩, h.2.1⟩
  have hs : strip F U (O \ Metric.closedBall P.y P.r) r ⊆ strip F U O r :=
    fun _ h => ⟨h.1, h.2.1⟩
  have hd : Disjoint (rectangle F P.X (O ∩ P.base) r)
      (strip F U (O \ Metric.closedBall P.y P.r) r) :=
    disjoint_left.mpr fun _ h h' => h'.2.2 (Metric.ball_subset_closedBall h.2.2)
  rw [← add_div, count, count, count, ← Nat.cast_add]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  rcases (strip F U O r).eq_empty_or_nonempty with h | h
  · have he := subset_empty_iff.mp (hl.trans h.subset)
    have he' := subset_empty_iff.mp (hs.trans h.subset)
    simp [he, he', dirichletCount]
  have ht := strip_open hu ho r
  exact count_add (one_le_two.trans (dim_ge F))
    (rect_open P.ho (ho.inter Metric.isOpen_ball) r)
    (strip_open hu (ho.sdiff Metric.isClosed_closedBall) r)
    ⟨ht, strip_bdd hu O hr, ht.measure_pos _ h⟩ hd hl hs _

/-- Remove a patch of largest height. Its spherical boundary has zero
measure, so both pieces can be taken open for lower bracketing. -/
theorem split_envelope {s : Finset (Patch F U)} {P : Patch F U} (hp : P ∈ s)
    (hmax : ∀ Q ∈ s, Q.height k ≤ P.height k) {O : Set (Euc F.p)} (ho : IsOpen O) :
    (∫ y in O, envelope s k y) =
      P.height k * vol (O ∩ P.base) +
        ∫ y in O \ Metric.closedBall P.y P.r, envelope (s.erase P) k y := by
  have hm : MeasurableSet (O ∩ P.base) := (ho.inter Metric.isOpen_ball).measurableSet
  have h1 : (∫ y in O ∩ P.base, envelope s k y) = P.height k * vol (O ∩ P.base) := by
    have he : EqOn (envelope s k) (fun _ => P.height k) (O ∩ P.base) :=
      fun y hy => le_antisymm (envelope_bound s k _ (sections_nonneg _ _ _) hmax y)
        (envelope_ge hp k hy.2)
    rw [setIntegral_congr_fun hm he, setIntegral_const, smul_eq_mul, mul_comm]
    rfl
  have h2 : (∫ y in O \ (O ∩ P.base), envelope s k y) =
      ∫ y in O \ Metric.closedBall P.y P.r, envelope (s.erase P) k y := by
    have ha : ∀ᵐ y : Euc F.p, y ∉ Metric.sphere P.y P.r := by
      rw [ae_iff]
      simpa only [not_not, ofPred_mem_eq] using
        Measure.addHaar_sphere_of_ne_zero (volume : Measure (Euc F.p)) P.y P.hr.ne'
    have he : O \ (O ∩ P.base) =ᵐ[volume] O \ Metric.closedBall P.y P.r := by
      filter_upwards [ha] with y hy
      simp only [Metric.mem_sphere] at hy
      simp only [Set.mem_sdiff, mem_inter_iff, Patch.base, Metric.mem_ball, Metric.mem_closedBall,
        le_iff_lt_or_eq, hy, or_false]
      tauto
    rw [setIntegral_congr_set he]
    apply setIntegral_congr_fun (ho.sdiff Metric.isClosed_closedBall).measurableSet
    intro y hy
    have hn : y ∉ P.base := fun h => hy.2 (Metric.ball_subset_closedBall h)
    have hh := envelope_insert (s.erase P) P k y
    rwa [Finset.insert_erase hp, indicator_of_notMem hn,
      max_eq_right (envelope_nonneg _ _ _)] at hh
  rw [setIntegral_sdiff hm (envelope_int s k).integrableOn inter_subset_left] at h2
  rw [← h1, ← h2, add_sub_cancel]

theorem lower_patches (hu : IsBoundedPosOpen U) (k : ℝ) (s : Finset (Patch F U))
    {O : Set (Euc F.p)} (ho : IsOpen O) :
    ∃ g : ℝ → ℝ, Tendsto g atTop (𝓝 (∫ y in O, envelope s k y)) ∧
      ∀ᶠ r in atTop, g r ≤ count (strip F U O r) k / r^F.p := by
  induction s using Finset.strongInductionOn generalizing O with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hn
    · refine ⟨fun _ => 0, ?_, ?_⟩
      · simp only [funext (envelope_empty (F := F) (U := U) k), integral_zero]
        exact tendsto_const_nhds
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      unfold count
      positivity
    obtain ⟨P, hp, hmax⟩ := s.exists_max_image (fun P => P.height k) hn
    obtain ⟨g, hg, hg'⟩ := ih (s.erase P) (Finset.erase_ssubset hp)
      (ho.sdiff (Metric.isClosed_closedBall (x := P.y) (ε := P.r)))
    have ht := rect_limit (F := F) P.ho (P.bound hu)
      (ho.inter (show IsOpen P.base from Metric.isOpen_ball))
      (Metric.isBounded_ball.subset inter_subset_right) k
    rw [split_envelope hp hmax ho]
    refine ⟨_, ht.add hg, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ), hg'] with r hr hh
    exact le_trans (add_le_add le_rfl hh) (strip_add P hu ho hr k)

/-- The prescribed frame, arbitrary orientation included. This one-sided
regular-section estimate suffices for recovery of the infimum. -/
theorem scalar_lower (F : Frame d) (hu : IsBoundedPosOpen U) (k : ℝ) {a : ℝ}
    (ha : a < F.model U k) :
    ∀ᶠ r in atTop, a < count (strip F U univ r) k / r^F.p := by
  obtain ⟨_, s, h⟩ := approximate F hu k
  obtain ⟨n, hn⟩ := (h.eventually_const_lt ha).exists
  obtain ⟨g, hg, hg'⟩ := lower_patches hu k (s n) isOpen_univ
  rw [setIntegral_univ] at hg
  filter_upwards [hg.eventually_const_lt hn, hg'] with r h1 h2
  exact h1.trans_le h2

end Stacks.Infimum
end
