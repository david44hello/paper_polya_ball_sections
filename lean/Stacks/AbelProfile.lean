-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.AbelPhase

@[expose] public section

noncomputable section
namespace Stacks.Abel

open MeasureTheory Filter Set Topology
open scoped ENNReal

open Drum hiding cap
open Stretch
open Classical

variable {d : ℕ} {F : Frame d} {V : Stretch.Domain d}
  {K : Stretch.Domain F.m} {r : Euc F.p → ℝ} {w : ℝ → ℝ} {k : ℝ}

def projection (F : Frame d) (V : Stretch.Domain d) : Set (Euc F.p) :=
  {y | (F.fiber V y).Nonempty}

def heights (F : Frame d) (V : Stretch.Domain d) := volume.restrict (projection F V)

theorem projection_eq (F : Frame d) (V : Stretch.Domain d) :
    projection F V = Prod.snd '' F.body V := by
  ext y
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨(x,y), hx, rfl⟩
  · rintro ⟨⟨x,y⟩, hx, rfl⟩
    exact ⟨x, hx⟩

theorem projection_open (F : Frame d) (hV : IsBoundedPosOpen V) :
    IsOpen (projection F V) := by
  rw [projection_eq]
  exact isOpenMap_snd _ (F.body_open hV)

theorem heights_finite (F : Frame d) (hV : IsBoundedPosOpen V) :
    IsFiniteMeasure (heights F V) := by
  constructor
  rw [heights, Measure.restrict_apply_univ, projection_eq]
  exact lt_of_le_of_lt (measure_mono (image_mono subset_closure))
    ((F.body_bounded hV).isCompact_closure.image continuous_snd).isBounded.measure_lt_top

theorem heights_pos (F : Frame d) (hV : IsBoundedPosOpen V) : 0 < (heights F V).real univ := by
  have := heights_finite F hV
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  rw [heights, Measure.restrict_apply_univ]
  apply ((projection_open F hV).measure_pos volume _).ne'
  rw [projection_eq]
  obtain ⟨x, hx⟩ := nonempty_of_measure_ne_zero hV.2.2.ne'
  exact ⟨_, F.chart.symm x, by simpa [Frame.body], rfl⟩

/-- No regularity or measurable choice of the translations is required. -/
structure Sections (F : Frame d) (V : Stretch.Domain d) (K : Stretch.Domain F.m)
    (r : Euc F.p → ℝ) (w : ℝ → ℝ) : Prop where
  one : F.p = 1
  base : IsBoundedPosOpen K
  law : Law (heights F V) r w
  shape : ∀ᵐ y ∂heights F V, ∃ q, F.fiber V y = translateSet (dilateSet (r y) K) q

theorem Sections.size (h : Sections F V K r w) (hV : IsBoundedPosOpen V) :
    F.size V = (∫ y, (r y)^F.m ∂heights F V) * vol K := by
  rw [← (F.volumes hV).2, ← integral_mul_const]
  have he : (∫ y in projection F V, vol (F.fiber V y)) =
      ∫ y, vol (F.fiber V y) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    simp [not_nonempty_iff_eq_empty.mp (show ¬ (F.fiber V y).Nonempty from hy), vol]
  rw [← he]
  apply integral_congr_ae
  filter_upwards [h.shape, h.law.range] with y hy hr
  obtain ⟨q, hq⟩ := hy
  simp only [hq, vol_translateSet, volume_dilate hr.1]

/-- A common finite set works for a whole bounded frequency interval,
even if radii approach zero. -/
theorem Sections.density (h : Sections F V K r w) (hV : IsBoundedPosOpen V) (b : ℝ) :
    ∃ S : Finset ℕ, ∀ k ∈ Ioc (0 : ℝ) b, ∀ᵐ y ∂heights F V,
      F.density V k y = c 1 * ∑ i ∈ S, √(k^2 - dirichletEig0 K i / (r y)^2) := by
  let S := (discrete F.hm K h.base (b^2)).toFinset
  refine ⟨S, fun k hk => ?_⟩
  filter_upwards [h.shape, h.law.range, ae_restrict_mem (projection_open F hV).measurableSet]
    with y hy hr hm
  obtain ⟨q, hq⟩ := hy
  have hu := F.fiber_domain hV (show (F.fiber V y).Nonempty from hm)
  have he (i : ℕ) : dirichletEig0 (F.fiber V y) i = dirichletEig0 K i / (r y)^2 := by
    rw [hq, dirichletEig0_translateSet, scaling _ K h.base _ hr.1]
  unfold Frame.density
  rw (occs := .pos [1]) [h.one]
  rw [finite_sum hu S]
  · simp_rw [he]
  · intro i hi
    have ht : b^2 ≤ dirichletEig0 K i :=
      le_of_not_gt fun ht => hi (Finite.mem_toFinset _ |>.mpr ht.le)
    rw [he, le_div_iff₀ (pow_pos hr.1 _)]
    exact (mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hr.1.le hr.2)).trans
      ((pow_le_pow_left₀ hk.1.le hk.2 2).trans ht)

theorem Sections.model (h : Sections F V K r w) (hV : IsBoundedPosOpen V) (b : ℝ) :
    ∃ S : Finset ℕ, ∀ k ∈ Ioc (0 : ℝ) b, Integrable (F.density V k) ∧ F.model V k =
      c 1 * ∑ i ∈ S, average (heights F V) r k (dirichletEig0 K i) := by
  have := heights_finite F hV
  obtain ⟨S, hd⟩ := h.density hV b
  refine ⟨S, fun k hk => ?_⟩
  have hs := hd k hk
  let f := fun i y => √(k^2 - dirichletEig0 K i / (r y)^2)
  have hi (i : ℕ) (_ : i ∈ S) : Integrable (f i) (heights F V) :=
    h.law.column hk.1 (positive_spectrum F.hm K h.base i).le
  have he : (projection F V).indicator (F.density V k) = F.density V k := by
    funext y
    by_cases hy : y ∈ projection F V
    · exact indicator_of_mem hy _
    rw [indicator_of_notMem hy]
    simp [Frame.density, sectionSum, rieszMean,
      not_nonempty_iff_eq_empty.mp (show ¬ (F.fiber V y).Nonempty from hy)]
  have hm := (projection_open F hV).measurableSet
  constructor
  · rw [← he, integrable_indicator_iff hm]
    exact ((integrable_finsetSum S hi).const_mul (c 1)).congr (hs.mono fun _ hy => hy.symm)
  · rw [Frame.model, ← he, integral_indicator hm]
    change (∫ y, F.density V k y ∂heights F V) = _
    rw [integral_congr_ae hs, integral_const_mul,
      integral_finsetSum _ hi]
    rfl

/-- Strictness for the actual integral of the section Riesz means at every
positive frequency. Both the volume and the spectrum allow translated sections. -/
theorem Sections.strict (h : Sections F V K r w) (hV : IsBoundedPosOpen V) (hk : 0 < k) :
    F.model V k < c d * F.size V * k^d := by
  have := heights_finite F hV
  obtain ⟨S, hm⟩ := h.model hV k
  have hs := (hm k ⟨hk, le_rfl⟩).2
  have he := h.law.compare (heights_pos F hV) F.hm h.base hk S
  have hd : F.m + 1 = d := by rw [← h.one, F.dim]
  rw [hd] at he
  rw [hs, h.size hV]
  exact he

theorem Sections.profile (h : Sections F V K r w) (hV : IsBoundedPosOpen V) (hk : 0 < k) :
    0 < F.profile V k :=
  (F.profile_pos_iff hV hk).mpr (h.strict hV hk)

theorem Sections.continuousAt_model (h : Sections F V K r w) (hV : IsBoundedPosOpen V)
    (hk : 0 < k) : ContinuousAt (F.model V) k := by
  obtain ⟨S, hs⟩ := h.model hV (k+1)
  let f := fun u : ℝ => c 1 * ∑ i ∈ S, u * H w (dirichletEig0 K i / u^2)
  have hf : ContinuousAt f k := by
    apply continuousAt_const.mul
    refine tendsto_finsetSum S fun i _ => ?_
    apply tendsto_id.mul
    have hi := positive_spectrum F.hm K h.base i
    have h₀ : 0 < dirichletEig0 K i / k^2 := div_pos hi (pow_pos hk _)
    exact ((H_continuous h.law.density.int).continuousAt (Ici_mem_nhds h₀)).comp
      (f := fun u => dirichletEig0 K i / u^2) (by fun_prop (disch := positivity))
  apply hf.congr
  filter_upwards [Ioo_mem_nhds hk (lt_add_one k)] with u hu
  rw [(hs u ⟨hu.1, hu.2.le⟩).2]
  simp only [f, h.law.average_eq hu.1]

/-- Strictness persists if the frequency in the count is raised slightly,
with the comparison volume still evaluated at the original frequency. -/
theorem Sections.right_margin (h : Sections F V K r w) (hV : IsBoundedPosOpen V)
    (hk : 0 < k) : ∃ t > k, F.model V t < c d * F.size V * k^d := by
  have he := (h.continuousAt_model hV hk).eventually (gt_mem_nhds (h.strict hV hk))
  exact (Frequently.and_eventually (frequently_gt_nhds k) he).exists

end Stacks.Abel
end
