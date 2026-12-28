-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.WallTrace

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Slabs Metric
open scoped ContDiff
namespace Stacks.WallCos

variable {d : ℕ} {W : ℝ → ℝ} {q : ℝ} (F : Chart d)

/-- Reflected part only. The factor 2s changes frequency to energy. -/
def image (F : Chart d) (W : ℝ → ℝ) (s : ℝ) :=
  2*s * ∫ ξ in closedBall (0 : Euc (d+1)) s, weight F 0 W ξ

def frozen (F : Chart d) (W : ℝ → ℝ) (q : ℝ) :=
  (∫ s in Ioc 0 q, image F W s) / q^(d+2)

theorem image_measurable (hw : Continuous W) (hs : HasCompactSupport W) :
    Measurable (image F W) := by
  let S := {p : ℝ × Euc (d+1) | dist p.2 0 ≤ p.1}
  have hm : MeasurableSet S := measurableSet_le (by fun_prop) (by fun_prop)
  have ht := (((weight_continuous F 0 hw hs).comp
    (continuous_snd (X := ℝ))).measurable.indicator hm).stronglyMeasurable
  have hi := (ht.integral_prod_right' (ν := volume)).measurable
  have he (s : ℝ) : (∫ ξ, S.indicator (fun p => weight F 0 W p.2) (s,ξ)) =
      ∫ ξ in closedBall (0 : Euc (d+1)) s, weight F 0 W ξ := by
    rw [← integral_indicator measurableSet_closedBall]
    rfl
  simp only [Function.comp_def,he] at hi
  exact (measurable_const.mul measurable_id).mul hi

theorem image_bound (hd : 1 ≤ d) (hw : ContDiff ℝ ∞ W) (hs : HasCompactSupport W)
    {s : ℝ} (h : 0 < s) :
    ‖image F W s + (2*(Stretch.c d/4)*W 0)*s^(d+1)‖ ≤ 2*(penalty d*cost W)*s^d := by
  have hr := reflection hd F h 0 hw hs
  simp only [mul_zero,sub_zero] at hr
  rw [image,Real.norm_eq_abs,pow_succ,show ∀ x : ℝ,
    2*s*x + (2*(Stretch.c d/4)*W 0)*(s^d*s) = 2*s*(x+Stretch.c d/4*s^d*W 0) by
      intro x; ring,abs_mul,abs_of_pos (by positivity : 0 < 2*s)]
  refine (mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 2*s)).trans_eq ?_
  field_simp

theorem moment (n : ℕ) (A : ℝ) (hq : 0 < q) :
    (∫ s in Ioc 0 q, A*s^n) = A * (q^(n+1)/((n:ℝ)+1)) := by
  rw [integral_const_mul,← intervalIntegral.integral_of_le hq.le,integral_pow,
    zero_pow (by omega : n+1 ≠ 0),sub_zero]

theorem image_mean (hd : 1 ≤ d) (hw : ContDiff ℝ ∞ W) (hs : HasCompactSupport W)
    (hq : 0 < q) :
    |(∫ s in Ioc 0 q, image F W s) + (2*(Stretch.c d/4)*W 0) *
      (q^(d+2)/((d:ℝ)+2))| ≤ 2*(penalty d*cost W)*(q^(d+1)/((d:ℝ)+1)) := by
  let A := 2*(Stretch.c d/4)*W 0
  let B := 2*(penalty d*cost W)
  have hi (C : ℝ) (n : ℕ) : IntegrableOn (fun s => C*s^n) (Ioc 0 q) :=
    (show Continuous (fun s : ℝ => C*s^n) by fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hb : ∀ᵐ s ∂volume.restrict (Ioc 0 q), ‖image F W s + A*s^(d+1)‖ ≤ B*s^d :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ h => image_bound F hd hw hs h.1
  have hu : IntegrableOn (fun s => image F W s + A*s^(d+1)) (Ioc 0 q) :=
    (hi B d).mono' (((image_measurable F hw.continuous hs).add
      (by fun_prop : Measurable fun s : ℝ => A*s^(d+1))).aestronglyMeasurable) hb
  have hv : IntegrableOn (image F W) (Ioc 0 q) := by
    have he := hu.sub (hi A (d+1))
    exact he.congr_fun (fun x _ => add_sub_cancel_right _ _) measurableSet_Ioc
  have he := norm_integral_le_of_norm_le (hi B d) hb
  rw [Real.norm_eq_abs,integral_add hv (hi A (d+1)),moment _ _ hq,moment _ _ hq,
      Nat.cast_add,Nat.cast_one,show (d:ℝ)+1+1 = d+2 by ring] at he
  exact he

/-- The normalized reflected term of the Dirichlet half-space.
The coefficient is independent of the chosen profile off the wall. -/
theorem frozen_limit (hd : 1 ≤ d) (hw : ContDiff ℝ ∞ W) (hs : HasCompactSupport W)
    (h0 : W 0 = 1) :
    Tendsto (frozen F W) atTop (𝓝 (-(2/((d:ℝ)+2)) * (Stretch.c d/4))) := by
  let B := 2*(penalty d*cost W) / ((d:ℝ)+1)
  rw [← tendsto_sub_nhds_zero_iff]
  have h : Tendsto (fun q : ℝ => B / q) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine squeeze_zero_norm' ?_ h
  filter_upwards [eventually_gt_atTop (0:ℝ)] with q hq
  have he := image_mean F hd hw hs hq
  rw [h0,mul_one] at he
  change ‖frozen F W q - _‖ ≤ B / q
  unfold frozen
  rw [Real.norm_eq_abs,show ∀ z : ℝ, z/q^(d+2) - -(2/((d:ℝ)+2))*(Stretch.c d/4) =
      (z + 2*(Stretch.c d/4)*(q^(d+2)/((d:ℝ)+2))) / q^(d+2) by
        intro z; field_simp; ring,abs_div,abs_of_pos (by positivity : 0 < q^(d+2))]
  refine (div_le_div_of_nonneg_right he (by positivity : 0 ≤ q^(d+2))).trans_eq ?_
  unfold B
  rw [pow_succ q (d+1)]
  field_simp

end Stacks.WallCos
