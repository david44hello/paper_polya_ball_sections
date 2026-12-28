-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.PolytopeSpectral

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Drum
open scoped Pointwise RealInnerProductSpace

namespace Stacks.Polytope

/-! ### Summing the localized discrepancies

Lengths here are in physical units. Thus g / r is the dimensionless patch
scale and the total packing volume is of order surface times inradius.
-/

variable {d M n : ℕ}

/-- Full disjoint balls give a packing estimate even at arbitrarily sharp corners. -/
theorem full_balls_volume (hd : 0 < d) (s : Finset (Fin n)) (x : Fin n → Euc d)
    (g : Fin n → ℝ) (hg : ∀ i, 0 < g i) {σ : ℝ} (hσ : 0 < σ)
    (hdj : (s : Set (Fin n)).PairwiseDisjoint fun i => Metric.ball (x i) (σ * g i)) :
    vol (⋃ i ∈ s, Metric.ball (x i) (σ * g i)) =
      unitBallVol d * σ^d * ∑ i ∈ s, g i^d := by
  have : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  change volume.real _ = _
  rw [measureReal_biUnion_finset hdj (fun _ _ => Metric.isOpen_ball.measurableSet)
    (fun _ _ => Metric.isBounded_ball.measure_lt_top.ne), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hp := mul_pos hσ (hg i)
  rw [measureReal_def, Measure.addHaar_ball volume _ hp.le, finrank_euclideanSpace_fin,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_pos hp d).le, mul_pow]
  unfold unitBallVol
  ring

/-- The codimension-two bound on the volume of the t-tube implies an O(t)
bound on the sum of the boundary weights. Induct on the patch set and halve
its maximum scale. This avoids rounding a wavelength to a dyadic radius. -/
theorem edge_sum (hd : 0 < d) (g : Fin n → ℝ) (hg : ∀ i, 0 < g i)
    {B R : ℝ} (hB : 0 ≤ B)
    (pack : ∀ (s : Finset (Fin n)) (t : ℝ), 0 < t → t ≤ R →
      (∀ i ∈ s, g i ≤ t) → ∑ i ∈ s, g i^d ≤ B * t^2)
    (s : Finset (Fin n)) {t : ℝ} (ht : 0 < t) (hr : t ≤ R)
    (hs : ∀ i ∈ s, g i ≤ t) : ∑ i ∈ s, g i^(d-1) ≤ 4 * B * t := by
  induction s using Finset.strongInductionOn generalizing t with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · rw [Finset.sum_empty]
      positivity
    obtain ⟨j,hj,hmax⟩ := s.exists_max_image g hne
    let m := g j
    have hm : 0 < m := hg j
    have hmt : m ≤ t := hs j hj
    let p := fun i => g i ≤ m/2
    have hsub : s.filter p ⊂ s := by
      refine (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr ⟨j,hj,?_⟩
      intro h
      have : m ≤ m / 2 := (Finset.mem_filter.mp h).2
      linarith
    have hsmall := ih _ hsub (half_pos hm) (by linarith)
      (fun i hi => (Finset.mem_filter.mp hi).2)
    have hlarge : (∑ i ∈ s with ¬ p i, g i^(d-1)) ≤ 2 * B * m := by
      apply le_of_mul_le_mul_left _ (half_pos hm)
      rw [Finset.mul_sum]
      calc
        _ ≤ ∑ i ∈ s with ¬ p i, g i^d := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hle : m/2 ≤ g i := (lt_of_not_ge (Finset.mem_filter.mp hi).2).le
          exact (mul_le_mul_of_nonneg_right hle (pow_pos (hg i) _).le).trans_eq
            (by rw [← pow_succ', Nat.sub_add_cancel hd])
        _ ≤ B * m^2 := pack _ m hm (hmt.trans hr) (fun i hi => hmax i (Finset.mem_filter.mp hi).1)
        _ = _ := by ring
    rw [← Finset.sum_filter_add_sum_filter_not s p]
    linarith [mul_le_mul_of_nonneg_left hmt hB]

/-- A squared partition on a measure, used on the bulk, boundary and diagonal
of the spectral projection separately. -/
structure Partition (ψ : Fin n → Euc d → ℝ) (μ : Measure (Euc d)) : Prop where
  integrable : ∀ i, Integrable (fun x => ψ i x ^ 2) μ
  unity : ∀ᵐ x ∂μ, ∑ i, ψ i x ^ 2 = 1

theorem Partition.sum {ψ : Fin n → Euc d → ℝ} {μ : Measure (Euc d)}
    (h : Partition ψ μ) : ∑ i, ∫ x, ψ i x ^ 2 ∂μ = μ.real univ := by
  rw [← integral_finsetSum _ (fun i _ => h.integrable i), integral_congr_ae
    (show (fun x => ∑ i, ψ i x ^ 2) =ᵐ[μ] fun _ => (1 : ℝ) from h.unity),
    integral_const, smul_eq_mul, mul_one]

/-- Data needed from localization. The two auxiliary measures stand for surface
measure and the diagonal spectral measure. Their construction and the local
trace estimates are hypotheses, independent of the summation below. -/
structure Patches (P : Body d M) (k : ℝ) (n : ℕ) where
  g : Fin n → ℝ
  positive : ∀ i, 0 < g i
  ψ : Fin n → Euc d → ℝ
  boundary : Measure (Euc d)
  spectral : Measure (Euc d)
  area : boundary.real univ = P.surface
  count : spectral.real univ = P.N k
  bulkPartition : Partition ψ (volume.restrict P.region)
  wallPartition : Partition ψ boundary
  tracePartition : Partition ψ spectral

namespace Patches

variable {P : Body d M} {k : ℝ} (L : Patches P k n)

def error (i : Fin n) : ℝ :=
  (∫ x, L.ψ i x ^ 2 ∂L.spectral)
    - c d * k^d * (∫ x in P.region, L.ψ i x ^ 2)
    + (c (d-1) / 4) * k^(d-1) * (∫ x, L.ψ i x ^ 2 ∂L.boundary)

theorem sum_error : ∑ i, L.error i = P.remainder k := by
  simp only [error, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    L.tracePartition.sum, L.wallPartition.sum, L.bulkPartition.sum, L.area, L.count,
    measureReal_restrict_apply_univ]
  change P.N k - c d * k^d * vol P.region + _ = _
  unfold Body.remainder Body.phase Body.wall
  ring

end Patches


namespace Patches

variable {P : Body d M} {k : ℝ} (L : Patches P k n)

/-- The coarse estimates are required even for patches at the wavelength floor.
For fixed δ, the small parameter η controls both the volume of the discarded
large patches and the local error on the retained ones. -/
structure Estimates (A δ η : ℝ) (bad : Finset (Fin n)) : Prop where
  rough : ∀ i, |L.error i| ≤ A * k^(d-1) * L.g i^(d-1)
  tube : ∀ (s : Finset (Fin n)) (t : ℝ), 0 < t → t ≤ δ * P.inradius →
    (∀ i ∈ s, L.g i ≤ t) → ∑ i ∈ s, L.g i^d ≤ A * P.surface / P.inradius * t^2
  discard : ∑ i ∈ bad, L.g i^d ≤ η * (δ * P.inradius) * P.surface
  packing : ∑ i, L.g i^d ≤ A * P.surface * P.inradius
  refined : ∀ i, δ * P.inradius < L.g i → i ∉ bad →
    |L.error i| ≤ η * k^(d-1) / P.inradius * L.g i^d

theorem global_error (hd : 0 < d) (hk : 0 < k)
    {A δ η : ℝ} (hA : 0 < A) (hδ : 0 < δ) (hη : 0 < η)
    {bad : Finset (Fin n)} (h : L.Estimates A δ η bad) :
    |P.remainder k| ≤ (4 * A^2 * δ + 2 * A * η) * P.wall k := by
  have hr := P.radius_pos
  have hs := P.surface_pos
  let t := δ * P.inradius
  have ht : 0 < t := mul_pos hδ hr
  let small := fun i => L.g i ≤ t
  let edge := Finset.univ.filter small
  let large := Finset.univ.filter fun i => ¬ small i
  have hedge : (∑ i ∈ edge, |L.error i|) ≤ 4 * A^2 * δ * P.wall k := by
    calc
      _ ≤ A * k^(d-1) * ∑ i ∈ edge, L.g i^(d-1) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ => h.rough i
      _ ≤ A * k^(d-1) * (4 * (A * P.surface / P.inradius) * t) :=
        mul_le_mul_of_nonneg_left
          (edge_sum hd L.g L.positive (by positivity) h.tube edge ht le_rfl
            (fun _ hi => (Finset.mem_filter.mp hi).2)) (by positivity)
      _ = _ := by unfold Body.wall t; field_simp
  have discard : (∑ i ∈ large with i ∈ bad, |L.error i|) ≤ A * η * P.wall k := by
    apply le_of_mul_le_mul_left _ ht
    rw [Finset.mul_sum]
    calc
      _ ≤ A * k^(d-1) * ∑ i ∈ large with i ∈ bad, L.g i^d := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' := (Finset.mem_filter.mp hi).1
        have hle : t ≤ L.g i := (lt_of_not_ge (Finset.mem_filter.mp hi').2).le
        apply (mul_le_mul_of_nonneg_left (h.rough i) ht.le).trans
        calc
          _ ≤ L.g i * (A * k^(d-1) * L.g i^(d-1)) :=
            mul_le_mul_of_nonneg_right hle
              (mul_nonneg (by positivity) (pow_pos (L.positive i) _).le)
          _ = _ := by
            rw [show L.g i^d = L.g i^(d-1) * L.g i by rw [← pow_succ, Nat.sub_add_cancel hd]]
            ring
      _ ≤ A * k^(d-1) * (η * t * P.surface) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine le_trans ?_ h.discard
        exact Finset.sum_le_sum_of_subset_of_nonneg (fun _ hi => (Finset.mem_filter.mp hi).2)
          (fun i _ _ => (pow_pos (L.positive i) _).le)
      _ = _ := by unfold Body.wall; ring
  have kept : (∑ i ∈ large with i ∉ bad, |L.error i|) ≤ A * η * P.wall k := by
    calc
      _ ≤ η * k^(d-1) / P.inradius * ∑ i ∈ large with i ∉ bad, L.g i^d := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i hi => ?_
        obtain ⟨hi',hi''⟩ := Finset.mem_filter.mp hi
        exact h.refined i (lt_of_not_ge (Finset.mem_filter.mp hi').2) hi''
      _ ≤ η * k^(d-1) / P.inradius * (A * P.surface * P.inradius) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine le_trans ?_ h.packing
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun i _ _ => (pow_pos (L.positive i) _).le)
      _ = _ := by unfold Body.wall; field_simp
  rw [← L.sum_error]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ small,
    ← Finset.sum_filter_add_sum_filter_not large (fun i => i ∈ bad)]
  exact (add_le_add hedge (add_le_add discard kept)).trans_eq (by ring)

end Patches

end Stacks.Polytope
end
