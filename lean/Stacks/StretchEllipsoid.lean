-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.StretchConstants

@[expose] public section

noncomputable section
namespace Stacks.Stretch

open Drum MeasureTheory Filter Set Topology
open scoped ContDiff ENNReal
open Classical

variable {d m : ℕ} {k t y : ℝ}

def EigenScaling (m : ℕ) : Prop :=
  ∀ U : Domain m, IsBoundedPosOpen U → ∀ r : ℝ, 0 < r → ∀ i,
    dirichletEig0 (dilateSet r U) i = dirichletEig0 U i / r^2

def radius (y : ℝ) := √(1-y^2)

theorem volume_dilate {r : ℝ} (hr : 0 < r) (U : Domain m) :
    vol (dilateSet r U) = r^m * vol U := by
  change (volume ((fun x => r⁻¹ • x) ⁻¹' U)).toReal = _
  rw [Measure.addHaar_preimage_smul _ (inv_ne_zero hr.ne'), finrank_euclideanSpace_fin,
    inv_pow, inv_inv, abs_of_pos (pow_pos hr _), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
  rfl

namespace Frame

variable (F : Frame d) (e : ℝ ≃ₗᵢ[ℝ] Euc F.p)

theorem ball_test (ξ : Euc F.m) (y : ℝ) :
    ξ ∈ F.fiber (ball d) (e y) ↔ ‖F.chart (ξ,0)‖^2 + y^2 < 1 := by
  change F.chart (ξ,e y) ∈ Metric.ball 0 1 ↔ _
  rw [Metric.mem_ball, dist_zero_right, ← sq_lt_sq₀ (norm_nonneg _) zero_le_one,
    F.metric, F.metric]
  simp

theorem ball_empty (hy : y ∉ Ioo (-1 : ℝ) 1) : F.fiber (ball d) (e y) = ∅ := by
  apply eq_empty_of_forall_notMem
  intro ξ h
  apply hy
  have hh := (F.ball_test e ξ y).mp h
  exact abs_lt.mp ((sq_lt_one_iff_abs_lt_one y).mp (by nlinarith [sq_nonneg ‖F.chart (ξ,0)‖]))

theorem ball_fiber (hy : y ∈ Ioo (-1 : ℝ) 1) :
    F.fiber (ball d) (e y) = dilateSet (radius y) (F.fiber (ball d) 0) := by
  have hr : 0 < radius y := Real.sqrt_pos.mpr (inside hy)
  ext ξ
  rw [F.ball_test e]
  change _ ↔ F.chart ((radius y)⁻¹ • ξ, 0) ∈ Metric.ball 0 1
  rw [show ((radius y)⁻¹ • ξ, (0 : Euc F.p)) = (radius y)⁻¹ • (ξ, (0 : Euc F.p)) by simp,
    Metric.mem_ball, dist_zero_right, map_smul, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hr), inv_mul_eq_div, div_lt_iff₀ hr, one_mul,
    ← sq_lt_sq₀ (norm_nonneg _) hr.le, radius, Real.sq_sqrt (inside hy).le]
  constructor <;> intro h <;> linarith

include e in
theorem ball_volume :
    F.size (ball d) = (∫ y in Ioo (-1 : ℝ) 1, (radius y)^F.m) * vol (F.fiber (ball d) 0) := by
  rw [← (F.volumes (ball_smooth d).1).2,
    ← e.measurePreserving.integral_comp e.toMeasurableEquiv.measurableEmbedding,
    ← integral_mul_const, ← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  dsimp only
  by_cases hy : y ∈ Ioo (-1 : ℝ) 1
  · have hr : 0 < radius y := Real.sqrt_pos.mpr (inside hy)
    rw [F.ball_fiber e hy, volume_dilate hr, indicator_of_mem hy]
  · rw [F.ball_empty e hy, indicator_of_notMem hy]
    simp [vol]

theorem center_domain : IsBoundedPosOpen (F.fiber (ball d) 0) := by
  apply F.fiber_domain (ball_smooth d).1
  refine ⟨0, ?_⟩
  change F.chart 0 ∈ Metric.ball 0 1
  rw [map_zero]
  exact Metric.mem_ball_self one_pos

include e in
theorem elliptic_sum (hp : F.p = 1) (hk : 0 < k)
    (dis : Discrete F.m) (scale : EigenScaling F.m) (sp : PositiveSpectrum F.m) :
    ∃ S : Finset ℕ, F.model (ball d) k =
      c 1 * ∑ i ∈ S, elliptic k (dirichletEig0 (F.fiber (ball d) 0) i) := by
  let K := F.fiber (ball d) 0
  let S := (dis K F.center_domain (k^2)).toFinset
  let f := fun i => ellipticColumn k (dirichletEig0 K i)
  have hi : ∀ i ∈ S, Integrable (f i) := by
    intro i _
    unfold f ellipticColumn
    rw [integrable_indicator_iff measurableSet_Ioo]
    have hh : IntegrableOn (fun _ => k) (Ioo (-1 : ℝ) 1) := integrableOn_const (by finiteness)
    apply hh.integrable.mono' (Measurable.aestronglyMeasurable (by fun_prop))
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_iff.mpr ⟨hk.le, sub_le_self _ (div_nonneg
      (sp K F.center_domain i).le (inside hy).le)⟩
  have eq : ∀ y, F.density (ball d) k (e y) = c 1 * ∑ i ∈ S, f i y := by
    intro y
    unfold density
    rw (occs := .pos [1]) [hp]
    by_cases hy : y ∈ Ioo (-1 : ℝ) 1
    · have hr : 0 < radius y := Real.sqrt_pos.mpr (inside hy)
      have hn : (F.fiber (ball d) (e y)).Nonempty := by
        refine ⟨0, (F.ball_test e 0 y).mpr ?_⟩
        change ‖F.chart 0‖^2 + y^2 < 1
        simpa using sub_pos.mp (inside hy)
      have hU := F.fiber_domain (ball_smooth d).1 hn
      rw [F.ball_fiber e hy] at hU ⊢
      rw [finite_sum hU S]
      · congr 1
        apply Finset.sum_congr rfl
        intro i _
        rw [scale _ F.center_domain _ hr, radius, Real.sq_sqrt (inside hy).le]
        exact (indicator_of_mem hy (fun y => √(k^2 - dirichletEig0 K i / (1-y^2)))).symm
      · intro i hi'
        have hle : k^2 ≤ dirichletEig0 K i :=
          le_of_not_gt fun h => hi' (Finite.mem_toFinset _ |>.mpr h.le)
        rw [scale _ F.center_domain _ hr, le_div_iff₀ (pow_pos hr _),
          radius, Real.sq_sqrt (inside hy).le]
        exact le_trans (mul_le_of_le_one_right (sq_nonneg _) (sub_le_self _ (sq_nonneg _))) hle
    · rw [F.ball_empty e hy]
      simp [sectionSum, rieszMean, f, ellipticColumn, indicator_of_notMem hy]
  refine ⟨S, ?_⟩
  rw [model, ← e.measurePreserving.integral_comp e.toMeasurableEquiv.measurableEmbedding]
  simp_rw [eq]
  rw [integral_const_mul, integral_finsetSum _ hi]
  simp only [f, ellipticColumn, integral_indicator measurableSet_Ioo, elliptic, K]

end Frame

def kernelSpace (k : ℝ) (ξ : Euc m) (y : ℝ) := √(k^2 - kinetic ξ / (1-y^2))

theorem kernelSpace_integrable (m : ℕ) (hk : 0 < k) :
    Integrable (Function.uncurry (kernelSpace (m := m) k))
      (volume.prod (volume.restrict (Ioo (-1 : ℝ) 1))) := by
  let S := Metric.ball (0 : Euc m) k ×ˢ (univ : Set ℝ)
  let μ : Measure (Euc m × ℝ) := volume.prod (volume.restrict (Ioo (-1 : ℝ) 1))
  have hi : Integrable (S.indicator (fun _ => k)) μ := by
    rw [integrable_indicator_iff (Metric.isOpen_ball.measurableSet.prod MeasurableSet.univ)]
    refine integrableOn_const ?_
    unfold μ
    rw [Measure.prod_prod, Measure.restrict_apply_univ]
    exact ENNReal.mul_ne_top measure_ball_lt_top.ne (by finiteness)
  apply hi.mono'
  · unfold Function.uncurry kernelSpace kinetic
    exact Measurable.aestronglyMeasurable (by fun_prop)
  · have hm : ∀ᵐ z ∂μ, z.2 ∈ Ioo (-1 : ℝ) 1 :=
      (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure (Euc m)))).ae
        (ae_restrict_mem measurableSet_Ioo)
    filter_upwards [hm] with z hz
    rcases z with ⟨ξ, y⟩
    change y ∈ Ioo (-1 : ℝ) 1 at hz
    change ‖√(k^2 - ‖ξ‖^2 / (1-y^2))‖ ≤ S.indicator (fun _ => k) (ξ,y)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    by_cases hx : ξ ∈ Metric.ball (0 : Euc m) k
    · rw [indicator_of_mem (show (ξ,y) ∈ S from ⟨hx, mem_univ _⟩)]
      exact Real.sqrt_le_iff.mpr ⟨hk.le, sub_le_self _ (div_nonneg (sq_nonneg _) (inside hz).le)⟩
    · rw [indicator_of_notMem (show (ξ,y) ∉ S from fun h => hx h.1)]
      apply le_of_eq
      apply Real.sqrt_eq_zero_of_nonpos
      rw [sub_nonpos, le_div_iff₀ (inside hz)]
      rw [Metric.mem_ball, dist_zero_right] at hx
      exact (mul_le_of_le_one_right (sq_nonneg _) (sub_le_self _ (sq_nonneg y))).trans
        (pow_le_pow_left₀ hk.le (le_of_not_gt hx) 2)

theorem kernelSpace_integral (m : ℕ) (k : ℝ) (hy : y ∈ Ioo (-1 : ℝ) 1) :
    (∫ ξ : Euc m, kernelSpace k ξ y) =
      (radius y)^m * ∫ ξ : Euc m, powerWeight k 1 (kinetic ξ) := by
  have hr : 0 < radius y := Real.sqrt_pos.mpr (inside hy)
  have he : (fun ξ : Euc m => kernelSpace k ξ y) =
      (fun ξ : Euc m => powerWeight k 1 (kinetic ((radius y)⁻¹ • ξ))) := by
    funext ξ
    rw [power_sqrt, pow_one, kernelSpace, kinetic, kinetic, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr), inv_mul_eq_div, div_pow, radius, Real.sq_sqrt (inside hy).le]
  rw [he]
  simpa only [finrank_euclideanSpace_fin, abs_of_pos (pow_pos hr m), smul_eq_mul] using
    Measure.integral_comp_inv_smul volume (fun ξ : Euc m => powerWeight k 1 (kinetic ξ)) (radius y)

theorem ellipse_integrals (d : ℕ) (dis : Discrete (d-1)) (scale : EigenScaling (d-1))
    (sp : PositiveSpectrum (d-1)) : EllipseIntegrals d := by
  intro F hp k hk
  have hm : F.m = d - 1 := by have := F.dim; omega
  have hd : F.m + 1 = d := by have := F.dim; omega
  obtain ⟨e⟩ : Nonempty (ℝ ≃ₗᵢ[ℝ] Euc F.p) := by rw [hp]; exact real_axis
  have hi := kernelSpace_integrable F.m hk
  refine ⟨hi.integral_prod_left, ?_, F.elliptic_sum e hp hk
    (by rw [hm]; exact dis) (by rw [hm]; exact scale) (by rw [hm]; exact sp)⟩
  have he := (power_integral F.m (p := 1) one_pos k hk).2
  rw [hd] at he
  have hsw : (∫ ξ : Euc F.m, elliptic k (kinetic ξ)) =
      (∫ y in Ioo (-1 : ℝ) 1, (radius y)^F.m) * ∫ ξ : Euc F.m, powerWeight k 1 (kinetic ξ) := by
    refine (integral_integral_swap hi).trans ?_
    rw [← integral_mul_const]
    exact setIntegral_congr_fun measurableSet_Ioo fun _ hy => kernelSpace_integral _ _ hy
  rw [hsw, F.ball_volume e, cap]
  have := Real.pi_pos
  field_simp
  linear_combination (vol (F.fiber (ball d) 0) * ∫ y in Ioo (-1 : ℝ) 1, (radius y)^F.m) * he

end Stacks.Stretch
end
