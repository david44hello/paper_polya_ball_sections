-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Drum
open scoped Pointwise RealInnerProductSpace

namespace Stacks.Polytope

/-! ### Open polytopes and inner parallel volume

The walls are unit-normal half spaces. Redundant inequalities are allowed. Surface
area is taken in the inner Minkowski convention, with a one-sided layer of width t.
The existence of the limit and the inradius bounds are proved below.
-/

/-- A nonempty bounded open intersection of at most M strict half spaces. -/
structure Body (d M : ℕ) where
  n : ℕ
  npos : 0 < n
  bound : n ≤ M
  normal : Fin n → Euc d
  offset : Fin n → ℝ
  unit : ∀ i, ‖normal i‖ = 1
  inside : ∃ x, ∀ i, ⟪normal i, x⟫ < offset i
  bounded : Bornology.IsBounded {x | ∀ i, ⟪normal i, x⟫ < offset i}

variable {d M : ℕ}

namespace Body

variable (P : Body d M)

def region : Set (Euc d) := {x | ∀ i, ⟪P.normal i, x⟫ < P.offset i}

def gap (i : Fin P.n) (x : Euc d) := P.offset i - ⟪P.normal i, x⟫

theorem mem_region {x : Euc d} : x ∈ P.region ↔ ∀ i, 0 < P.gap i x := by
  simp only [region, Set.mem_ofPred_eq, gap, sub_pos]

theorem nonempty : P.region.Nonempty := P.inside

theorem isOpen : IsOpen P.region := by
  simp only [region, ofPred_forall]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt (continuous_const.inner continuous_id) continuous_const

theorem convex : Convex ℝ P.region := by
  intro x hx y hy a b ha hb hab i
  rw [inner_add_right, inner_smul_right, inner_smul_right]
  have hh : 0 < a * P.gap i x + b * P.gap i y := by
    rcases ha.eq_or_lt with he | hl
    · have : 0 < b := by linarith
      exact add_pos_of_nonneg_of_pos (mul_nonneg ha ((P.mem_region.mp hx) i).le)
        (mul_pos this ((P.mem_region.mp hy) i))
    exact add_pos_of_pos_of_nonneg (mul_pos hl ((P.mem_region.mp hx) i))
      (mul_nonneg hb ((P.mem_region.mp hy) i).le)
  unfold gap at hh
  nlinarith [congrArg (fun z => z * P.offset i) hab]

theorem volume_pos : 0 < vol P.region :=
  ENNReal.toReal_pos (P.isOpen.measure_pos volume P.nonempty).ne' P.bounded.measure_lt_top.ne

theorem gap_continuous (i : Fin P.n) : Continuous (P.gap i) :=
  continuous_const.sub (continuous_const.inner continuous_id)

theorem ball_subset_iff (x : Euc d) {r : ℝ} (hr : 0 < r) :
    Metric.ball x r ⊆ P.region ↔ ∀ i, r ≤ P.gap i x := by
  constructor
  · intro h i
    have h0 := P.mem_region.mp (h (Metric.mem_ball_self hr)) i
    by_contra! hlt
    have hm : x + P.gap i x • P.normal i ∈ Metric.ball x r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        P.unit, mul_one, Real.norm_eq_abs, abs_of_pos h0]
      exact hlt
    have hi := h hm i
    rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, P.unit] at hi
    unfold gap at hi
    linarith
  · intro h y hy i
    have he := (le_abs_self _).trans (abs_real_inner_le_norm (P.normal i) (y - x))
    rw [P.unit, one_mul, inner_sub_right, ← dist_eq_norm] at he
    have hh := h i
    unfold gap at hh
    linarith [Metric.mem_ball.mp hy]

def radii : Set ℝ := {r | 0 < r ∧ ∃ x, Metric.ball x r ⊆ P.region}

def inradius : ℝ := sSup P.radii

def diameter : ℝ := Metric.diam P.region

theorem radii_nonempty : P.radii.Nonempty := by
  obtain ⟨x,hx⟩ := P.nonempty
  obtain ⟨r,hr,h⟩ := Metric.isOpen_iff.mp P.isOpen x hx
  exact ⟨r,hr,x,h⟩

theorem radii_bdd : BddAbove P.radii := by
  let i : Fin P.n := ⟨0,P.npos⟩
  have : Nontrivial (Euc d) := ⟨P.normal i, 0, by
    intro h
    simpa [h] using P.unit i⟩
  refine ⟨P.diameter / 2, ?_⟩
  rintro r ⟨hr,x,h⟩
  have hle := Metric.diam_mono h P.bounded
  rw [Metric.diam_ball_eq x hr.le] at hle
  unfold diameter
  linarith

theorem radius_pos : 0 < P.inradius := by
  obtain ⟨r,hr⟩ := P.radii_nonempty
  exact hr.1.trans_le (le_csSup P.radii_bdd hr)

theorem exists_smaller_ball {r : ℝ} (hr : 0 < r) (h : r < P.inradius) :
    r ∈ P.radii := by
  obtain ⟨s,⟨_,x,hx⟩,hlt⟩ := exists_lt_of_lt_csSup P.radii_nonempty h
  exact ⟨hr,x,(Metric.ball_subset_ball hlt.le).trans hx⟩

def layer (t : ℝ) : Set (Euc d) :=
  {x ∈ P.region | ∃ i, P.gap i x ≤ t}

theorem layer_subset (t : ℝ) : P.layer t ⊆ P.region := fun _ h => h.1

theorem layer_measurable (t : ℝ) : MeasurableSet (P.layer t) := by
  simp only [layer, ofPred_and, ofPred_exists, ofPred_mem_eq]
  exact P.isOpen.measurableSet.inter (MeasurableSet.iUnion fun i =>
    (isClosed_le (P.gap_continuous i) continuous_const).measurableSet)

theorem layer_mono : Monotone P.layer := by
  rintro a b hab x ⟨hx,i,hi⟩
  exact ⟨hx,i,hi.trans hab⟩

theorem layer_full : P.layer P.inradius = P.region := by
  refine Set.Subset.antisymm (P.layer_subset _) fun x hx => ⟨hx, ?_⟩
  have : Nonempty (Fin P.n) := ⟨⟨0,P.npos⟩⟩
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_min_image (fun i => P.gap i x) Finset.univ_nonempty
  have hp := P.mem_region.mp hx i
  exact ⟨i,le_csSup P.radii_bdd ⟨hp,x,(P.ball_subset_iff x hp).mpr
    (fun j => hi j (Finset.mem_univ j))⟩⟩


/-- A nearest wall, breaking ties by index so even duplicate walls cause no overlap. -/
def cell (i : Fin P.n) : Set (Euc d) :=
  {x | (∀ j, P.gap i x ≤ P.gap j x) ∧ (∀ j, j < i → P.gap i x < P.gap j x)}

theorem cell_measurable (i : Fin P.n) : MeasurableSet (P.cell i) := by
  simp only [cell, ofPred_and, ofPred_forall]
  exact (MeasurableSet.iInter fun j =>
    (isClosed_le (P.gap_continuous i) (P.gap_continuous j)).measurableSet).inter
    (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    (isOpen_lt (P.gap_continuous i) (P.gap_continuous j)).measurableSet)

theorem exists_cell (x : Euc d) : ∃ i, x ∈ P.cell i := by
  have : Nonempty (Fin P.n) := ⟨⟨0,P.npos⟩⟩
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_min_image (fun i => P.gap i x) Finset.univ_nonempty
  obtain ⟨j,hj,hmin⟩ := Set.exists_min_image {j | P.gap j x = P.gap i x} id
    (Set.toFinite _) ⟨i,rfl⟩
  change P.gap j x = P.gap i x at hj
  refine ⟨j, fun l => hj.le.trans (hi l (Finset.mem_univ _)), fun l hl => ?_⟩
  rw [hj]
  exact (hi l (Finset.mem_univ _)).lt_of_ne fun he => hl.not_ge (hmin l he.symm)

theorem cell_disjoint {i j : Fin P.n} (h : i ≠ j) : Disjoint (P.cell i) (P.cell j) := by
  apply Set.disjoint_left.mpr
  intro x hi hj
  rcases lt_or_gt_of_ne h with hlt | hlt
  · exact (hj.2 _ hlt).not_ge (hi.1 j)
  exact (hi.2 _ hlt).not_ge (hj.1 i)

theorem layer_split (t : ℝ) :
    vol (P.layer t) = ∑ i, vol (P.layer t ∩ P.cell i) := by
  have hu : P.layer t = ⋃ i, P.layer t ∩ P.cell i := by
    ext x
    simp [P.exists_cell x]
  change volume.real _ = ∑ i, volume.real _
  conv_lhs => rw [hu]
  apply measureReal_iUnion_fintype
  · intro i j hij
    exact Disjoint.mono Set.inter_subset_right Set.inter_subset_right (P.cell_disjoint hij)
  · exact fun i => (P.layer_measurable t).inter (P.cell_measurable i)
  exact fun _ => (P.bounded.subset (Set.inter_subset_left.trans (P.layer_subset t))).measure_lt_top.ne

theorem move_gap (x : Euc d) (i : Fin P.n) (a : ℝ) :
    P.gap i (x + a • P.normal i) = P.gap i x - a := by
  simp only [gap, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, P.unit]
  ring

theorem move_other (x : Euc d) (i j : Fin P.n) {a : ℝ} (ha : 0 ≤ a) :
    P.gap j x - a ≤ P.gap j (x + a • P.normal i) := by
  have hi := (le_abs_self _).trans (abs_real_inner_le_norm (P.normal j) (P.normal i))
  rw [P.unit, P.unit, one_mul] at hi
  simp only [gap, inner_add_right, inner_smul_right]
  linarith [mul_le_mul_of_nonneg_left hi ha]

/-- Translating the deeper part of each cell towards its wall preserves the
nearest wall and takes it into a shallower layer of the same thickness. -/
theorem layer_subadditive {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    vol (P.layer (a+b)) ≤ vol (P.layer a) + vol (P.layer b) := by
  rw [P.layer_split, P.layer_split a, P.layer_split b, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  let f := fun x => x + a • P.normal i
  let A := P.layer a ∩ P.cell i
  let B := P.layer b ∩ P.cell i
  have hsub : P.layer (a+b) ∩ P.cell i ⊆ A ∪ f ⁻¹' B := by
    rintro x ⟨⟨hx,j,hj⟩,hi⟩
    by_cases h : P.gap i x ≤ a
    · exact Or.inl ⟨⟨hx,i,h⟩,hi⟩
    have hm := P.move_gap x i a
    have hl (l) := (sub_le_sub_right (hi.1 l) a).trans (P.move_other x i l ha)
    refine Or.inr ⟨⟨P.mem_region.mpr (fun l => (sub_pos.mpr (lt_of_not_ge h)).trans_le
      (hl l)), i, ?_⟩, fun l => hm.le.trans (hl l), fun l hli => ?_⟩
    · change P.gap i (x + a • P.normal i) ≤ b
      linarith [hi.1 j]
    exact hm.trans_lt ((sub_lt_sub_right (hi.2 l hli) a).trans_le (P.move_other x i l ha))
  have hb : volume (f ⁻¹' B) = volume B := measure_preimage_add_right volume _ _
  have hf : volume (A ∪ f ⁻¹' B) ≠ ⊤ := by
    refine ((measure_union_le _ _).trans_lt ?_).ne
    rw [hb]
    exact ENNReal.add_lt_top.mpr
      ⟨(P.bounded.subset (Set.inter_subset_left.trans (P.layer_subset a))).measure_lt_top,
       (P.bounded.subset (Set.inter_subset_left.trans (P.layer_subset b))).measure_lt_top⟩
  refine (measureReal_mono hsub hf).trans ?_
  change _ ≤ (volume A).toReal + (volume B).toReal
  rw [← hb]
  exact measureReal_union_le A (f ⁻¹' B)


theorem layer_upper {r : ℝ} (hr : r ∈ P.radii) {t : ℝ} (ht : 0 < t) :
    vol (P.layer t) / t ≤ d * vol P.region / r := by
  obtain ⟨hr,z,hz⟩ := hr
  have hv := P.volume_pos
  have hd : 1 ≤ (d : ℝ) := by
    by_cases h : d = 0
    · subst d
      let i : Fin P.n := ⟨0,P.npos⟩
      have he : P.normal i = 0 := Subsingleton.elim _ _
      have hf := P.unit i
      simp [he] at hf
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
  have hf : volume P.region ≠ ⊤ := P.bounded.measure_lt_top.ne
  rw [div_le_div_iff₀ ht hr]
  by_cases h : t < r
  · let u := t / r
    have hu : 0 < u := div_pos ht hr
    have hu' : 0 < 1 - u := sub_pos.mpr ((div_lt_one hr).mpr h)
    let S := u • z +ᵥ ((1-u) • P.region)
    have sub : S ⊆ P.region \ P.layer t := by
      rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
      have hi (i) : t < P.gap i (u • z + (1-u) • x) := by
        have h₁ := mul_le_mul_of_nonneg_left ((P.ball_subset_iff z hr).mp hz i) hu.le
        have h₂ := mul_pos hu' (P.mem_region.mp hx i)
        have ht' : u * r = t := div_mul_cancel₀ t hr.ne'
        unfold gap at *
        rw [inner_add_right, inner_smul_right, inner_smul_right]
        linarith
      exact ⟨P.mem_region.mpr fun i => ht.trans (hi i), fun ⟨_,i,he⟩ => (hi i).not_ge he⟩
    have hm : vol S ≤ vol P.region - vol (P.layer t) := by
      change volume.real _ ≤ volume.real _ - volume.real _
      rw [← measureReal_sdiff (P.layer_subset _) (P.layer_measurable _) hf]
      exact measureReal_mono sub (measure_ne_top_of_subset Set.sdiff_subset hf)
    have he : vol S = (1-u)^d * vol P.region := by
      unfold vol S
      rw [measure_vadd, Measure.addHaar_smul_of_nonneg volume hu'.le,
        finrank_euclideanSpace_fin, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (pow_nonneg hu'.le _)]
    have hpow := one_add_mul_le_pow (a := -u) (by linarith) d
    rw [← sub_eq_add_neg] at hpow
    rw [he] at hm
    have h₃ := (mul_le_mul_of_nonneg_right hpow hv.le).trans hm
    have h₄ : u * r = t := div_mul_cancel₀ t hr.ne'
    linarith [mul_le_mul_of_nonneg_right h₃ hr.le, congrArg (fun w => (d : ℝ) * vol P.region * w) h₄]
  · have hle : vol (P.layer t) ≤ vol P.region := measureReal_mono (P.layer_subset _) hf
    exact mul_le_mul (hle.trans (le_mul_of_one_le_left hv.le hd)) (le_of_not_gt h) hr.le (by positivity)
  

/-- Surface area via inner Minkowski content. See `surface_limit`. -/
def surface : ℝ := sSup ((fun t => vol (P.layer t) / t) '' Ioi 0)

theorem surface_ge {t : ℝ} (ht : 0 < t) : vol (P.layer t) / t ≤ P.surface := by
  refine le_csSup ?_ ⟨t,ht,rfl⟩
  obtain ⟨r,hr⟩ := P.radii_nonempty
  exact ⟨_,by rintro _ ⟨s,hs,rfl⟩; exact P.layer_upper hr hs⟩

theorem volume_le_surface_mul_radius : vol P.region ≤ P.surface * P.inradius := by
  have h := P.surface_ge P.radius_pos
  rw [P.layer_full, div_le_iff₀ P.radius_pos] at h
  exact h

theorem surface_pos : 0 < P.surface :=
  pos_of_mul_pos_left (P.volume_pos.trans_le P.volume_le_surface_mul_radius) P.radius_pos.le

theorem surface_mul_radius_le : P.surface * P.inradius ≤ d * vol P.region := by
  rw [mul_comm, ← le_div_iff₀ P.surface_pos]
  refine csSup_le P.radii_nonempty fun r hr => ?_
  rw [le_div_iff₀ P.surface_pos, mul_comm, ← le_div_iff₀ hr.1]
  refine csSup_le ((show (Ioi (0 : ℝ)).Nonempty from ⟨1,zero_lt_one⟩).image _) ?_
  rintro _ ⟨s,hs,rfl⟩
  exact P.layer_upper hr hs

theorem layer_multiple {s : ℝ} (hs : 0 < s) (n : ℕ) :
    vol (P.layer (n*s)) ≤ n * vol (P.layer s) := by
  induction n with
  | zero =>
    have he : P.layer 0 = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro x ⟨hx,i,hi⟩
      exact (P.mem_region.mp hx i).not_ge hi
    simp [he, vol]
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, add_mul, one_mul]
    exact (P.layer_subadditive (mul_nonneg (Nat.cast_nonneg n) hs.le) s).trans
      (add_le_add_left ih _)

theorem layer_compare {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    vol (P.layer t) / (t+s) ≤ vol (P.layer s) / s := by
  let N := ⌈t/s⌉₊
  have h₁ : t ≤ (N : ℝ) * s := (div_le_iff₀ hs).mp (Nat.le_ceil _)
  have h₂ : (N : ℝ) * s ≤ t+s := by
    have h := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_pos ht hs).le) hs
    rw [add_mul, one_mul, div_mul_cancel₀ _ hs.ne'] at h
    exact h.le
  have h₃ : vol (P.layer t) ≤ (N : ℝ) * vol (P.layer s) :=
    (measureReal_mono (P.layer_mono h₁)
      (P.bounded.subset (P.layer_subset _)).measure_lt_top.ne).trans (P.layer_multiple hs N)
  rw [div_le_div_iff₀ (add_pos ht hs) hs]
  calc
    _ ≤ N * vol (P.layer s) * s := mul_le_mul_of_nonneg_right h₃ hs.le
    _ = vol (P.layer s) * (N*s) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h₂ ENNReal.toReal_nonneg

/-- The quotient converges through all positive widths, without any regularity
assumption at corners. -/
theorem surface_limit :
    Tendsto (fun t => vol (P.layer t) / t) (𝓝[>] (0 : ℝ)) (𝓝 P.surface) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨_,⟨t,ht,rfl⟩,hlt⟩ := exists_lt_of_lt_csSup
      ((show (Ioi (0 : ℝ)).Nonempty from ⟨1,zero_lt_one⟩).image _) ha
    change 0 < t at ht
    have hl : Tendsto (fun s => vol (P.layer t) / (t + s)) (𝓝[>] (0 : ℝ))
        (𝓝 (vol (P.layer t) / t)) := by
      simpa only [Pi.div_def, add_zero] using (tendsto_const_nhds (x := vol (P.layer t))).div
        (tendsto_const_nhds.add (show Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds)) (show t + 0 ≠ 0 by linarith)
    filter_upwards [hl.eventually (lt_mem_nhds hlt), self_mem_nhdsWithin] with s h hs
    exact h.trans_le (P.layer_compare hs ht)
  · intro b hb
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (P.surface_ge hs).trans_lt hb


/-- The signed slacks of the nearest planes compute the metric distance
to the complement, even in a presentation with redundant inequalities. -/
theorem distance_to_complement {x : Euc d} (hx : x ∈ P.region)
    {i : Fin P.n} (hi : x ∈ P.cell i) :
    Metric.infDist x P.regionᶜ = P.gap i x := by
  let y := x + P.gap i x • P.normal i
  have hp := P.mem_region.mp hx i
  have hy : y ∈ P.regionᶜ := by
    intro h
    have h' := P.mem_region.mp h i
    unfold y at h'
    rw [P.move_gap] at h'
    linarith
  refine le_antisymm ((Metric.infDist_le_dist_of_mem hy).trans_eq ?_)
    ((Metric.le_infDist ⟨y,hy⟩).mpr ?_)
  · rw [dist_comm,dist_eq_norm]
    unfold y
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hp,P.unit,mul_one]
  · intro z hz
    by_contra! h
    exact hz ((P.ball_subset_iff x hp).mpr hi.1
      (Metric.mem_ball.mpr (by rwa [dist_comm])))

theorem layer_eq (t : ℝ) :
    P.layer t = {x ∈ P.region | Metric.infDist x P.regionᶜ ≤ t} := by
  ext x
  obtain ⟨i,hi⟩ := P.exists_cell x
  constructor
  · rintro ⟨hx,j,hj⟩
    exact ⟨hx,(P.distance_to_complement hx hi).trans_le ((hi.1 j).trans hj)⟩
  · rintro ⟨hx,h⟩
    exact ⟨hx,i,(P.distance_to_complement hx hi).symm.trans_le h⟩

theorem inner_minkowski_content :
    Tendsto (fun t => vol {x ∈ P.region | Metric.infDist x P.regionᶜ ≤ t} / t)
      (𝓝[>] (0 : ℝ)) (𝓝 P.surface) := by
  simpa only [P.layer_eq] using P.surface_limit

end Body

end Stacks.Polytope
end
