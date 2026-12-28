-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.AbelConvex
public import Stacks.ProfileConvex

@[expose] public section

noncomputable section
namespace Stacks.Abel

open MeasureTheory Filter Set Topology
open scoped ENNReal

open Drum hiding cap
open Stretch Profile

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {r : Y → ℝ}
  {w : ℝ → ℝ} {k t : ℝ}

/-- The equality is on the whole real line. Thus neither endpoint can
carry mass. All radius hypotheses are relative to the height measure. -/
structure Law (μ : Measure Y) (r : Y → ℝ) (w : ℝ → ℝ) : Prop where
  meas : AEMeasurable r μ
  range : ∀ᵐ y ∂μ, r y ∈ Ioc (0 : ℝ) 1
  density : Density w
  map : μ.map (fun y => (r y)^2) =
    (volume.restrict (Ioo 0 1)).withDensity (fun s => ENNReal.ofReal (w s))

/-- For a finite height measure the distributional identity supplies the
integrability of the density. All measurability is relative to the relevant sets. -/
theorem Law.of_map [IsFiniteMeasure μ] (hr : AEMeasurable r μ)
    (hpos : ∀ᵐ y ∂μ, 0 < r y)
    (hw : AEMeasurable w (volume.restrict (Ioo 0 1)))
    (hn : ∀ᵐ s ∂volume.restrict (Ioo 0 1), 0 ≤ w s)
    (he : μ.map (fun y => (r y)^2) =
      (volume.restrict (Ioo 0 1)).withDensity (fun s => ENNReal.ofReal (w s)))
    {g : ℝ → ℝ} (hg : AntitoneOn g (Ioo 0 1))
    (hrep : ∀ᵐ s ∂volume.restrict (Ioo 0 1), √((1-s)/s) * w s = g s) :
    Law μ r w := by
  refine ⟨hr, ?_, ⟨⟨hw.aestronglyMeasurable, ?_⟩, hn, g, hg, hrep⟩, he⟩
  · have hs : ∀ᵐ s ∂μ.map (fun y => (r y)^2), s ∈ Ioo (0 : ℝ) 1 := by
      rw [he]
      exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioo)
    filter_upwards [hpos, ae_of_ae_map (hr.pow_const 2) hs] with y hy hy'
    exact ⟨hy, (lt_of_le_of_lt (le_abs_self _) ((sq_lt_one_iff_abs_lt_one _).mp hy'.2)).le⟩
  · rw [hasFiniteIntegral_iff_ofReal hn]
    have hfin := measure_lt_top (μ.map (fun y => (r y)^2)) univ
    rwa [he, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hfin

/-- This includes s = 0 and s = 1 even though the representative
condition on the density uses only the open interval. -/
theorem Law.no_atoms (h : Law μ r w) (s : ℝ) : μ {y | (r y)^2 = s} = 0 := by
  have he : (μ.map (fun y => (r y)^2)) {s} = 0 := by
    rw [h.map]
    exact withDensity_absolutelyContinuous _ _ (measure_singleton s)
  rw [Measure.map_apply_of_aemeasurable (h.meas.pow_const 2) (measurableSet_singleton _)] at he
  exact he

/-- The half-order weight averaged over the actual radii. -/
def average (μ : Measure Y) (r : Y → ℝ) (k t : ℝ) :=
  ∫ y, √(k^2 - t / (r y)^2) ∂μ

theorem Law.integral (h : Law μ r w) {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ y, f ((r y)^2) ∂μ) = ∫ s in Ioo (0 : ℝ) 1, w s * f s := by
  rw [← integral_map (h.meas.pow_const 2) hf.aestronglyMeasurable, h.map,
    integral_withDensity_eq_integral_toReal_smul₀
      h.density.int.aemeasurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) f]
  apply integral_congr_ae
  filter_upwards [h.density.nonneg] with s hs
  rw [ENNReal.toReal_ofReal hs, smul_eq_mul]

theorem Law.average_eq (h : Law μ r w) (hk : 0 < k) (t : ℝ) :
    average μ r k t = k * H w (t/k^2) := by
  unfold average
  rw [h.integral (f := fun s => √(k^2 - t/s)) (by fun_prop), H, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  have he : k^2 - t/s = k^2 * (1 - t/k^2/s) := by
    have := hs.1
    field_simp
  dsimp only
  rw [he, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hk.le, mul_left_comm]

theorem Law.average_zero (hk : 0 < k) (μ : Measure Y) (r : Y → ℝ) :
    average μ r k 0 = μ.real univ * k := by
  simp [average, Real.sqrt_sq hk.le, integral_const, smul_eq_mul]

theorem Law.H_zero (h : Law μ r w) : H w 0 = μ.real univ := by
  simpa only [zero_div, one_mul, mul_one] using
    ((h.average_eq zero_lt_one 0).symm.trans (Law.average_zero zero_lt_one μ r))

theorem Law.positive_near_zero (h : Law μ r w) (hm : 0 < μ.real univ) :
    ∀ᶠ z in 𝓝[≥] (0 : ℝ), 0 < H w z := by
  have h₀ : 0 < H w 0 := h.H_zero.symm ▸ hm
  exact (H_continuous h.density.int 0 le_rfl).eventually (lt_mem_nhds h₀)

theorem Law.weight (h : Law μ r w) (hk : 0 < k) :
    ConvexWeight (average μ r k) := by
  have eq : average μ r k = fun t => k * H w (t/k^2) := funext (h.average_eq hk)
  refine ⟨?_, ?_, fun _ _ => integral_nonneg fun _ => Real.sqrt_nonneg _, k^2, ?_⟩
  · rw [eq]
    apply ConvexOn.smul (c := k) hk.le
    refine ⟨convex_Ici _, ?_⟩
    intro x hx y hy a b ha hb hab
    simp only [smul_eq_mul, add_div, mul_div_assoc]
    exact h.density.convex.2 (div_nonneg hx (sq_nonneg k))
      (div_nonneg hy (sq_nonneg k)) ha hb hab
  · rw [eq]
    exact continuousOn_const.mul ((H_continuous h.density.int).comp'
      (continuousOn_id.div_const _) (fun _ ht => div_nonneg ht (sq_nonneg _)))
  · intro t ht
    unfold average
    apply integral_eq_zero_of_ae
    filter_upwards [h.range] with y hy
    apply Real.sqrt_eq_zero_of_nonpos
    rw [sub_nonpos, le_div_iff₀ (pow_pos hy.1 _)]
    exact (mul_le_of_le_one_right (sq_nonneg _)
      (pow_le_one₀ hy.1.le hy.2)).trans ht

theorem Law.column [IsFiniteMeasure μ] (h : Law μ r w) (hk : 0 < k) (ht : 0 ≤ t) :
    Integrable (fun y => √(k^2 - t / (r y)^2)) μ := by
  apply (integrable_const k).mono'
  · exact (aemeasurable_const.sub (aemeasurable_const.div
      (h.meas.pow_const 2))).sqrt.aestronglyMeasurable
  · filter_upwards with y
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_iff.mpr ⟨hk.le, sub_le_self _ (div_nonneg ht (sq_nonneg _))⟩

theorem Law.strict (h : Law μ r w) (hmass : 0 < μ.real univ)
    {m : ℕ} (hm : 0 < m) {K : Stretch.Domain m} (hK : IsBoundedPosOpen K)
    (hk : 0 < k) (S : Finset ℕ) :
    (∑ i ∈ S, average μ r k (dirichletEig0 K i)) <
      cap K * ∫ ξ : Euc m, average μ r k (kinetic ξ) := by
  apply strict_convex hm hK S (h.weight hk)
  rw [Law.average_zero hk]
  exact mul_pos hmass hk

end Stacks.Abel
end
