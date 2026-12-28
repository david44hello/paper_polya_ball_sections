-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.StretchHigh

@[expose] public section

noncomputable section
namespace Stacks.Stretch

open Drum MeasureTheory Filter Set Topology
open scoped ContDiff ENNReal
open Classical

variable {d : ℕ} {U : Domain d}

/-- Inverse coordinates for the finite part of a singular-value splitting.
The norm identity allows an arbitrary orthogonal factor. -/
structure Frame (d : ℕ) where
  m : ℕ
  p : ℕ
  hm : 0 < m
  hp : 0 < p
  dim : m + p = d
  B : Fin m → ℝ
  sorted : Monotone B
  first : B ⟨0, hm⟩ = 1
  chart : (Euc m × Euc p) ≃L[ℝ] Euc d
  metric : ∀ x y, ‖chart (x, y)‖ ^ 2 = (∑ i, (x i / B i) ^ 2) + ‖y‖ ^ 2

def sectionSum {m : ℕ} (p : ℕ) (S : Domain m) (k : ℝ) : ℝ :=
  c p * rieszMean ((p : ℝ) / 2) S (k ^ 2)

def phase {m : ℕ} (d : ℕ) (S : Domain m) (k : ℝ) : ℝ := c d * vol S * k ^ d

theorem phase_pos {m : ℕ} {S : Domain m} (h : IsBoundedPosOpen S)
    {k : ℝ} (hk : 0 < k) : 0 < phase d S k :=
  mul_pos (mul_pos (c_pos d) (vol_pos h)) (pow_pos hk _)

namespace Frame

variable (F : Frame d)

def body (U : Domain d) := F.chart ⁻¹' U
def size (U : Domain d) := (volume (F.body U)).toReal
def fiber (U : Domain d) (y : Euc F.p) : Domain F.m := {x | F.chart (x, y) ∈ U}
def density (U : Domain d) (k : ℝ) (y : Euc F.p) := sectionSum F.p (F.fiber U y) k
def model (U : Domain d) (k : ℝ) := ∫ y, F.density U k y
def profile (U : Domain d) (k : ℝ) :=
  (1 + k) * (c d - F.model U k / (F.size U * k ^ d))

theorem body_open (h : IsBoundedPosOpen U) : IsOpen (F.body U) :=
  h.1.preimage F.chart.continuous

theorem body_bounded (h : IsBoundedPosOpen U) : Bornology.IsBounded (F.body U) := by
  apply (h.2.1.isCompact_closure.image F.chart.symm.continuous).isBounded.subset
  exact fun z hz => ⟨F.chart z, subset_closure hz, F.chart.symm_apply_apply z⟩

theorem size_pos (h : IsBoundedPosOpen U) : 0 < F.size U := by
  obtain ⟨z, hz⟩ := nonempty_of_measure_ne_zero h.2.2.ne'
  apply ENNReal.toReal_pos _ (F.body_bounded h).measure_lt_top.ne
  apply ((F.body_open h).measure_pos volume _).ne'
  exact ⟨F.chart.symm z, by simpa [body]⟩

theorem fiber_open (h : IsBoundedPosOpen U) (y : Euc F.p) : IsOpen (F.fiber U y) :=
  (F.body_open h).preimage (continuous_id.prodMk continuous_const)

theorem fiber_domain (h : IsBoundedPosOpen U) {y : Euc F.p}
    (hy : (F.fiber U y).Nonempty) : IsBoundedPosOpen (F.fiber U y) := by
  refine ⟨F.fiber_open h y, ?_, (F.fiber_open h y).measure_pos _ hy⟩
  apply ((F.body_bounded h).isCompact_closure.image continuous_fst).isBounded.subset
  exact fun x hx => ⟨(x, y), subset_closure hx, rfl⟩

theorem fiber_convex (h : Convex ℝ U) (y : Euc F.p) : Convex ℝ (F.fiber U y) := by
  intro x hx z hz a b ha hb hsum
  have ht := h (show F.chart (x, y) ∈ U from hx) (show F.chart (z, y) ∈ U from hz) ha hb hsum
  rw [← map_smul, ← map_smul, ← map_add] at ht
  change F.chart (a • x + b • z, a • y + b • y) ∈ U at ht
  rw [← add_smul, hsum, one_smul] at ht
  exact ht

/-- Actual Fubini identity in the coordinates of the limiting body. -/
theorem volumes (h : IsBoundedPosOpen U) :
    Integrable (fun y => vol (F.fiber U y)) ∧ (∫ y, vol (F.fiber U y)) = F.size U := by
  let f := (F.body U).indicator (1 : Euc F.m × Euc F.p → ℝ)
  have hf : Integrable f (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (integrable_indicator_iff (F.body_open h).measurableSet).mpr
      (integrableOn_const (F.body_bounded h).measure_lt_top.ne)
  have eq : (fun y => vol (F.fiber U y)) = fun y => ∫ x, f (x, y) := by
    funext y
    exact (integral_indicator_one (μ := volume) (F.fiber_open h y).measurableSet).symm
  rw [eq]
  refine ⟨hf.integral_prod_right, ?_⟩
  rw [← integral_prod_symm f hf, ← Measure.volume_eq_prod]
  exact integral_indicator_one (F.body_open h).measurableSet

theorem profile_pos_iff (h : IsBoundedPosOpen U) {k : ℝ} (hk : 0 < k) :
    0 < F.profile U k ↔ F.model U k < c d * F.size U * k ^ d := by
  rw [profile, mul_pos_iff_of_pos_left (by positivity), sub_pos,
    div_lt_iff₀ (mul_pos (F.size_pos h) (pow_pos hk _)), mul_assoc]

/-- The contact set cannot have full measure. This version allows equality
on a positive-measure set of nonempty fibers. -/
theorem positive_of_no_contact (h : IsBoundedPosOpen U) {k : ℝ} (hk : 0 < k)
    (hi : Integrable (F.density U k))
    (hle : ∀ᵐ y, F.density U k y ≤ phase d (F.fiber U y) k)
    (hne : ¬ ∀ᵐ y, F.density U k y = phase d (F.fiber U y) k) :
    0 < F.profile U k := by
  have hg : Integrable (fun y => phase d (F.fiber U y) k) :=
    ((F.volumes h).1.const_mul (c d)).mul_const _
  have ht := lt_of_le_of_ne (integral_mono_ae hi hg hle)
    (fun eq => hne ((integral_eq_iff_of_ae_le hi hg hle).mp eq))
  rw [F.profile_pos_iff h hk]
  unfold phase at ht
  rw [integral_mul_const, integral_const_mul, (F.volumes h).2] at ht
  exact ht

theorem positive_of_sections (h : IsBoundedPosOpen U) {k : ℝ} (hk : 0 < k)
    (hi : Integrable (F.density U k))
    (hs : ∀ᵐ y, (F.fiber U y).Nonempty →
      F.density U k y < phase d (F.fiber U y) k) :
    0 < F.profile U k := by
  apply F.positive_of_no_contact h hk hi
  · filter_upwards [hs] with y hy
    by_cases hn : (F.fiber U y).Nonempty
    · exact (hy hn).le
    · simp [density, sectionSum, phase, not_nonempty_iff_eq_empty.mp hn, rieszMean, vol]
  · intro he
    have hz : (fun y => vol (F.fiber U y)) =ᵐ[volume] (fun _ => 0) := by
      filter_upwards [he, hs] with y hy hy'
      have hn : ¬ (F.fiber U y).Nonempty := fun h' => (hy' h').ne hy
      simp [not_nonempty_iff_eq_empty.mp hn, vol]
    have hv := (F.volumes h).2
    rw [integral_congr_ae hz, integral_zero] at hv
    exact (F.size_pos h).ne hv

end Frame

/-- Analytic data for a nested limit, first in stretch at fixed mesh,
then in the mesh. The inequalities are eventual and need no uniformity
in the mesh parameter. -/
structure Brackets {p : ℕ} (r : ℕ → ℝ) (f : Euc p → ℝ) where
  lo : ℕ → Euc p → ℝ
  hi : ℕ → Euc p → ℝ
  g : Euc p → ℝ
  hg : Integrable g
  meas : ∀ i, AEStronglyMeasurable (lo i) volume ∧ AEStronglyMeasurable (hi i) volume
  dom : ∀ i, ∀ᵐ y, ‖lo i y‖ ≤ g y ∧ ‖hi i y‖ ≤ g y
  reg : ∀ᵐ y, Tendsto (fun i => lo i y) atTop (𝓝 (f y)) ∧
    Tendsto (fun i => hi i y) atTop (𝓝 (f y))
  boxes : ∀ i, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
    (∫ y, lo i y) - ε ≤ r j ∧ r j ≤ (∫ y, hi i y) + ε

theorem Brackets.integrable {p : ℕ} {r : ℕ → ℝ} {f : Euc p → ℝ} (a : Brackets r f) :
    Integrable f := by
  apply a.hg.mono' (aestronglyMeasurable_of_tendsto_ae atTop
    (fun i => (a.meas i).1) (a.reg.mono fun _ h => h.1))
  filter_upwards [a.reg, ae_all_iff.mpr a.dom] with y hy hh
  exact le_of_tendsto' hy.1.norm fun i => (hh i).1

theorem Brackets.limit {p : ℕ} {r : ℕ → ℝ} {f : Euc p → ℝ} (a : Brackets r f) :
    Tendsto r atTop (𝓝 (∫ y, f y)) := by
  have hl := tendsto_integral_of_dominated_convergence (F := a.lo) (f := f) a.g
    (fun i => (a.meas i).1) a.hg (fun i => (a.dom i).mono fun _ h => h.1)
    (a.reg.mono fun _ h => h.1)
  have hu := tendsto_integral_of_dominated_convergence (F := a.hi) (f := f) a.g
    (fun i => (a.meas i).2) a.hg (fun i => (a.dom i).mono fun _ h => h.2)
    (a.reg.mono fun _ h => h.2)
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨i, hi, hj⟩ := ((Metric.tendsto_nhds.mp hl (ε/2) (by positivity)).and
    (Metric.tendsto_nhds.mp hu (ε/2) (by positivity))).exists
  filter_upwards [a.boxes i (ε/2) (by positivity)] with j hj'
  rw [Real.dist_eq, abs_lt] at hi hj ⊢
  constructor <;> linarith

/-- Missing finite-frequency inputs: extraction of the singular-value splitting,
volume convergence and the two box comparisons with regular-section convergence.
J is the longitudinal Jacobian in shortest-axis units. -/
def BoxLimits (d : ℕ) : Prop :=
  ∀ (x : ℕ → Test d) (U : Domain d) (q : ℕ) (k : ℝ), Limit x U → 1 ≤ q → q < d →
    Tendsto (fun j => (x j).ratio q) atTop atTop → 0 < k →
    Tendsto (fun j => (x j).freq) atTop (𝓝 k) →
    ∃ (F : Frame d) (φ : ℕ → ℕ) (J : ℕ → ℝ), q ≤ F.p ∧ StrictMono φ ∧ (∀ j, 0 < J j) ∧
      Tendsto (fun j => (x (φ j)).weight / J j) atTop (𝓝 (F.size U * k ^ d)) ∧
      Nonempty (Brackets (fun j => count (x (φ j)).D (x (φ j)).k / J j) (F.density U k))

theorem BoxLimits.profile_limit (hb : BoxLimits d) {x : ℕ → Test d}
    (h : Limit x U) {q : ℕ} (hq : 1 ≤ q) (hd : q < d)
    (ha : Tendsto (fun j => (x j).ratio q) atTop atTop)
    {k : ℝ} (hk : 0 < k) (ht : Tendsto (fun j => (x j).freq) atTop (𝓝 k)) :
    ∃ (F : Frame d) (φ : ℕ → ℕ), q ≤ F.p ∧ StrictMono φ ∧ Integrable (F.density U k) ∧
      Tendsto (fun j => (x (φ j)).deficit) atTop (𝓝 (F.profile U k)) := by
  obtain ⟨F, φ, J, hp, hφ, hj, hv, ⟨a⟩⟩ := hb x U q k h hq hd ha hk ht
  have hn := a.limit.div hv (mul_pos (F.size_pos h.smooth.1) (pow_pos hk _)).ne'
  have hl := (tendsto_const_nhds (x := (1 : ℝ)) |>.add (ht.comp hφ.tendsto_atTop)).mul
    ((tendsto_const_nhds (x := c d)).sub hn)
  refine ⟨F, φ, hp, hφ, a.integrable, hl.congr' (Eventually.of_forall fun i => ?_)⟩
  simp only [Function.comp_apply, Pi.div_apply, Test.deficit, div_div_div_cancel_right₀ (hj i).ne']

end Stacks.Stretch
end
