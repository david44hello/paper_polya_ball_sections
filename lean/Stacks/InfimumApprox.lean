-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.InfimumSections

@[expose] public section

noncomputable section
namespace Stacks.Infimum

open Drum MeasureTheory Filter Set Topology Stacks.Stretch
open scoped ENNReal ContDiff
open Classical

/-!
## Approximating the section integral

A patch contributes its section sum on an open ball in the base.
Use the maximum of finitely many such contributions so that a base
point in the overlap is counted just once.
-/

variable {d : ℕ} {F : Frame d} {U : Set (Euc d)}

def envelope (s : Finset (Patch F U)) (k : ℝ) (y : Euc F.p) : ℝ :=
  ↑(s.sup fun P => (P.base.indicator (fun _ => P.height k) y).toNNReal)

theorem envelope_nonneg (s : Finset (Patch F U)) (k : ℝ) (y : Euc F.p) :
    0 ≤ envelope s k y := NNReal.coe_nonneg _

theorem envelope_empty (k : ℝ) (y : Euc F.p) :
    envelope (∅ : Finset (Patch F U)) k y = 0 := by simp [envelope]

theorem envelope_insert (s : Finset (Patch F U)) (P : Patch F U) (k : ℝ) (y : Euc F.p) :
    envelope (insert P s) k y =
      max (P.base.indicator (fun _ => P.height k) y) (envelope s k y) := by
  have hp : 0 ≤ P.base.indicator (fun _ => P.height k) y :=
    indicator_nonneg (fun _ _ => sections_nonneg _ _ _) _
  rw [envelope, Finset.sup_insert]
  change max ((P.base.indicator (fun _ => P.height k) y).toNNReal : ℝ) (envelope s k y) = _
  rw [Real.coe_toNNReal _ hp]

theorem envelope_le (hu : IsBoundedPosOpen U) (s : Finset (Patch F U)) (k : ℝ) (y : Euc F.p) :
    envelope s k y ≤ F.density U k y := by
  induction s using Finset.induction_on with
  | empty => rw [envelope_empty]; exact sections_nonneg _ _ _
  | @insert P s _ ih =>
    rw [envelope_insert]
    refine max_le ?_ ih
    by_cases hy : y ∈ P.base
    · rw [indicator_of_mem hy]; exact P.le_density hu hy k
    rw [indicator_of_notMem hy]
    exact sections_nonneg _ _ _

theorem envelope_ge {s : Finset (Patch F U)} {P : Patch F U} (hp : P ∈ s)
    (k : ℝ) {y : Euc F.p} (hy : y ∈ P.base) :
    P.height k ≤ envelope s k y := by
  have he : insert P s = s := Finset.insert_eq_of_mem hp
  rw [← he, envelope_insert, indicator_of_mem hy]
  exact le_max_left _ _

theorem envelope_bound (s : Finset (Patch F U)) (k b : ℝ) (hb : 0 ≤ b)
    (hs : ∀ P ∈ s, P.height k ≤ b) (y : Euc F.p) : envelope s k y ≤ b := by
  induction s using Finset.induction_on with
  | empty => rw [envelope_empty]; exact hb
  | @insert P s _ ih =>
    rw [envelope_insert]
    simp only [Finset.forall_mem_insert] at hs
    refine max_le ?_ (ih hs.2)
    by_cases hy : y ∈ P.base
    · rw [indicator_of_mem hy]; exact hs.1
    rw [indicator_of_notMem hy]; exact hb

theorem envelope_int (s : Finset (Patch F U)) (k : ℝ) : Integrable (envelope s k) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [funext (envelope_empty (F := F) (U := U) k)]
    exact integrable_zero _ _ _
  | @insert P s _ ih =>
    have hp : Integrable (P.base.indicator (fun _ => P.height k)) :=
      (integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr
        (integrableOn_const measure_ball_lt_top.ne)
    rw [funext (envelope_insert s P k)]
    exact hp.sup ih

theorem density_majorant (F : Frame d) (hu : IsBoundedPosOpen U) (k : ℝ) :
    ∃ g, Integrable g ∧ ∀ y, F.density U k y ≤ g y := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_ball 0).mp (F.body_bounded hu)
  let S := Metric.ball (0 : Euc F.m) (1+|R|)
  let T := Metric.ball (0 : Euc F.p) (1+|R|)
  have hs : IsBoundedPosOpen S := ⟨Metric.isOpen_ball, Metric.isBounded_ball,
    Metric.measure_ball_pos _ _ (by positivity)⟩
  have hst : F.body U ⊆ S ×ˢ T := by
    intro z hz
    have hh := (Metric.mem_ball.mp (hR hz)).trans_le (le_abs_self _)
    rw [Prod.dist_eq, max_lt_iff] at hh
    exact ⟨Metric.mem_ball.mpr (hh.1.trans (lt_one_add _)),
      Metric.mem_ball.mpr (hh.2.trans (lt_one_add _))⟩
  refine ⟨T.indicator (fun _ => sectionSum F.p S k),
    (integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr
      (integrableOn_const measure_ball_lt_top.ne), ?_⟩
  intro y
  by_cases hy : y ∈ T
  · rw [indicator_of_mem hy]
    exact sections_mono F.hm F.hp (F.fiber_open hu y) hs
      (fun x hx => (hst (show (x, y) ∈ F.body U from hx)).1) k
  have he : F.fiber U y = ∅ := eq_empty_of_forall_notMem fun x hx =>
    hy (hst (show (x, y) ∈ F.body U from hx)).2
  simp [Frame.density, he, sectionSum, rieszMean, hy]

/-- A countable cover of the positive subgraph by product patches gives
finite lower approximations, even when a section has many components. -/
theorem approximate (F : Frame d) (hu : IsBoundedPosOpen U) (k : ℝ) :
    Integrable (F.density U k) ∧ ∃ s : ℕ → Finset (Patch F U),
      Tendsto (fun n => ∫ y, envelope (s n) k y) atTop (𝓝 (F.model U k)) := by
  let G := {z : Euc F.p × ℝ | 0 ≤ z.2 ∧ z.2 < F.density U k z.1}
  let W := fun P : Patch F U => P.base ×ˢ Iio (P.height k)
  have hc : G ⊆ ⋃ P, W P := by
    rintro ⟨y, t⟩ ⟨ht, h⟩
    obtain ⟨P, hy, hp⟩ := patches_approximate F hu y ht h
    exact mem_iUnion.mpr ⟨P, hy, hp⟩
  have : Nonempty (Patch F U) :=
    ⟨⟨∅, isOpen_empty, 0, 1, one_pos, by simp⟩⟩
  obtain ⟨P, hP⟩ := (HereditarilyLindelofSpace.isLindelof G).indexed_countable_subcover
    W (fun _ => Metric.isOpen_ball.prod isOpen_Iio) hc
  let s := fun n => (Finset.range n).image P
  have ht (y) : Tendsto (fun n => envelope (s n) k y) atTop (𝓝 (F.density U k y)) := by
    apply tendsto_order.mpr
    constructor
    · intro a ha
      rcases lt_or_ge a 0 with h | h
      · exact Eventually.of_forall fun _ => h.trans_le (envelope_nonneg _ _ _)
      obtain ⟨i, hy, hi⟩ := mem_iUnion.mp (hP (show (y, a) ∈ G from ⟨h, ha⟩))
      filter_upwards [eventually_gt_atTop i] with n hn
      exact lt_of_lt_of_le hi (envelope_ge (s := s n)
        (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hn, rfl⟩) k hy)
    exact fun b hb => Eventually.of_forall fun n => (envelope_le hu (s n) k y).trans_lt hb
  obtain ⟨g, hg, hb⟩ := density_majorant F hu k
  have hmeas (n) := (envelope_int (s n) k).aestronglyMeasurable
  have hl := Eventually.of_forall (f := ae volume) ht
  refine ⟨hg.mono' (aestronglyMeasurable_of_tendsto_ae atTop hmeas hl) ?_, s,
    tendsto_integral_of_dominated_convergence (F := fun n => envelope (s n) k) g hmeas hg ?_ hl⟩
  · exact Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ F.density U k y from sections_nonneg _ _ _)]
      exact hb y
  · exact fun n => Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (envelope_nonneg _ _ _)]
      exact (envelope_le hu (s n) k y).trans (hb y)

end Stacks.Infimum
end
