-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.StretchWaves

@[expose] public section

noncomputable section
namespace Stacks.Stretch

open Drum MeasureTheory Filter Set Topology
open scoped ContDiff ENNReal
open Classical

variable {d : ℕ} {k u t : ℝ}

/-- The integrated one-axis weight. Real.sqrt is zero on negative arguments. -/
def elliptic (k t : ℝ) := ∫ y in Ioo (-1 : ℝ) 1, √(k^2 - t / (1 - y^2))

def z (k t : ℝ) := max (1 - (k^2)⁻¹ * t) 0
def den (k u t : ℝ) := √(1 - u^2 * z k t)
def kernel (k u t : ℝ) := (k * √(1 - u^2)) * (z k t * (1 / den k u t))

theorem inside {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) : 0 < 1 - y^2 := by
  nlinarith [mul_pos (sub_pos.mpr hy.2) (sub_pos.mpr hy.1)]

theorem elliptic_cont (k : ℝ) : ContinuousOn (elliptic k) (Ici 0) := by
  refine continuousOn_of_dominated (F := fun t y : ℝ => √(k^2 - t / (1 - y^2)))
    (bound := fun _ => √(k^2)) ?_ ?_ (integrableOn_const (by finiteness)) ?_
  · intro t _
    exact Measurable.aestronglyMeasurable (by fun_prop)
  · intro t ht
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (-1 : ℝ)) (b := 1))]
      with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (sub_le_self _ (div_nonneg ht (inside hy).le))
  · exact Eventually.of_forall fun y => Continuous.continuousOn (by fun_prop)

theorem elliptic_support (k : ℝ) (ht : k^2 ≤ t) : elliptic k t = 0 := by
  have h : EqOn (fun y : ℝ => √(k^2 - t / (1 - y^2))) (fun _ => 0) (Ioo (-1) 1) := by
    intro y hy
    apply Real.sqrt_eq_zero_of_nonpos
    rw [sub_nonpos, le_div_iff₀ (inside hy)]
    exact le_trans (mul_le_of_le_one_right (sq_nonneg k) (sub_le_self _ (sq_nonneg y))) ht
  rw [elliptic, setIntegral_congr_fun measurableSet_Ioo h, integral_zero]

theorem elliptic_positive (hk : 0 < k) :
    ∃ r : ℝ, 0 < r ∧ ∀ t ∈ Ico 0 r, 0 < elliptic k t := by
  have hp : 0 < elliptic k 0 := by
    simp only [elliptic, zero_div, sub_zero, Real.sqrt_sq hk.le, setIntegral_const,
      Real.volume_real_Ioo, smul_eq_mul]
    exact mul_pos (lt_max_of_lt_left (by norm_num)) hk
  have hv : {t | 0 < elliptic k t} ∈ 𝓝[Ici (0 : ℝ)] 0 :=
    ((elliptic_cont k) 0 le_rfl).eventually (lt_mem_nhds hp)
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhdsWithin_iff.mp hv
  refine ⟨r, hr, fun t ht => hs ⟨?_, ht.1⟩⟩
  simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1] using ht.2

theorem z_convex (k : ℝ) : ConvexOn ℝ (Ici 0) (z k) :=
  ((convexOn_const 1 (convex_Ici _)).sub
    ((concaveOn_id (convex_Ici _)).smul (inv_nonneg.mpr (sq_nonneg k)))).sup
    (convexOn_const 0 (convex_Ici _))

theorem den_pos (k : ℝ) (hu : u ∈ Ioo (-1 : ℝ) 1) (ht : 0 ≤ t) : 0 < den k u t := by
  have h : z k t ≤ 1 := max_le (sub_le_self _ (mul_nonneg
    (inv_nonneg.mpr (sq_nonneg _)) ht)) zero_le_one
  exact Real.sqrt_pos.mpr (sub_pos.mpr ((mul_le_of_le_one_right (sq_nonneg u) h).trans_lt
    (sub_pos.mp (inside hu))))

theorem inv_mix {x y a b : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    1 / (a*x+b*y) ≤ a*(1/x)+b*(1/y) := by
  have h : 0 < a*x+b*y := by
    rcases ha.eq_or_lt with h | h
    · subst a
      simp at hab
      rw [hab]
      positivity
    · positivity
  field_simp
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x-y)),
    congrArg (fun z => z^2*(x*y)) hab]

/-- An alternative to expanding the binomial series. The reciprocal of a
positive concave square root is convex. Its variation agrees with that of z. -/
theorem kernel_convex (hk : 0 < k) (hu : u ∈ Ioo (-1 : ℝ) 1) :
    ConvexOn ℝ (Ici 0) (kernel k u) := by
  have hc : ConcaveOn ℝ (Ici 0) (fun t => 1-u^2*z k t) :=
    (concaveOn_const 1 (convex_Ici _)).sub ((z_convex k).smul (sq_nonneg u))
  have hinv : ConvexOn ℝ (Ici 0) (fun t => 1 / den k u t) := by
    refine ⟨convex_Ici _, ?_⟩
    intro x hx y hy a b ha hb hab
    have hx' := den_pos k hu hx
    have hy' := den_pos k hu hy
    have hs := (Real.concaveOn_rpow (p := 1/2) (by norm_num) (by norm_num)).2
      (Real.sqrt_pos.mp hx').le (Real.sqrt_pos.mp hy').le ha hb hab
    simp only [← Real.sqrt_eq_rpow, smul_eq_mul] at hs
    have hm : a * den k u x + b * den k u y ≤ den k u (a • x + b • y) :=
      hs.trans (Real.sqrt_le_sqrt (hc.2 hx hy ha hb hab))
    have hp : 0 < a * den k u x + b * den k u y := by
      rcases ha.eq_or_lt with e | e
      · subst a
        simp at hab
        simpa [hab] using hy'
      · positivity
    exact (one_div_le_one_div_of_le hp hm).trans (inv_mix hx' hy' ha hb hab)
  have hmv : MonovaryOn (z k) (fun t => 1 / den k u t) (Ici 0) := by
    intro x hx y hy h
    exact le_of_not_gt fun h' => h.not_ge
      (one_div_le_one_div_of_le (den_pos _ hu hx) (Real.sqrt_le_sqrt
        (sub_le_sub_left (mul_le_mul_of_nonneg_left h'.le (sq_nonneg _)) _)))
  exact ((z_convex k).mul hinv (fun _ _ => le_max_right _ _)
    (fun _ hx => (one_div_pos.mpr (den_pos _ hu hx)).le) hmv).smul
      (mul_nonneg hk.le (Real.sqrt_nonneg _))

/-- Scalar substitution y = sqrt(z) u and integrability of the new integrand. -/
def KernelChange : Prop :=
  ∀ k : ℝ, 0 < k → ∀ t : ℝ, 0 ≤ t →
    IntegrableOn (fun u => kernel k u t) (Ioo (-1 : ℝ) 1) ∧
      elliptic k t = ∫ u in Ioo (-1 : ℝ) 1, kernel k u t

theorem elliptic_convex (h : KernelChange) (hk : 0 < k) :
    ConvexOn ℝ (Ici 0) (elliptic k) := by
  refine ⟨convex_Ici _, ?_⟩
  intro x hx y hy a b ha hb hab
  have hz := (convex_Ici (0 : ℝ)) hx hy ha hb hab
  obtain ⟨fx, ex⟩ := h k hk x hx
  obtain ⟨fy, ey⟩ := h k hk y hy
  obtain ⟨fz, ez⟩ := h k hk _ hz
  rw [ez, ex, ey]
  simp only [smul_eq_mul]
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (fx.integrable.const_mul _) (fy.integrable.const_mul _)]
  refine integral_mono_ae fz ((fx.integrable.const_mul a).add (fy.integrable.const_mul b)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  exact (kernel_convex hk hu).2 hx hy ha hb hab

/-- Central-section dilation and the two Fubini calculations needed for
one long axis of an ellipsoid. Neither identity compares the two sides. -/
def EllipseIntegrals (d : ℕ) : Prop :=
  ∀ (F : Frame d), F.p = 1 → ∀ k : ℝ, 0 < k →
    let K := F.fiber (ball d) 0
    Integrable (fun ξ : Euc F.m => elliptic k (kinetic ξ)) ∧
    c 1 * (cap K * ∫ ξ : Euc F.m, elliptic k (kinetic ξ)) = c d * F.size (ball d) * k^d ∧
    ∃ S : Finset ℕ, F.model (ball d) k = c 1 * ∑ i ∈ S, elliptic k (dirichletEig0 K i)

theorem elliptic_profile (hc : KernelChange) (he : EllipseIntegrals d) (F : Frame d)
    (hp : F.p = 1) (fw : FourierInput F.m) (hk : 0 < k) :
    0 < F.profile (ball d) k := by
  have hb := (ball_smooth d).1
  have hn : (F.fiber (ball d) 0).Nonempty := by
    refine ⟨0, ?_⟩
    change F.chart 0 ∈ Metric.ball 0 1
    rw [map_zero]
    exact Metric.mem_ball_self one_pos
  obtain ⟨hi, hphase, S, hs⟩ := he F hp k hk
  obtain ⟨w⟩ := fw _ (F.fiber_domain hb hn) S _ (elliptic_cont k) ⟨_, fun _ h => elliptic_support k h⟩
  rw [F.profile_pos_iff hb hk, hs, ← hphase]
  exact mul_lt_mul_of_pos_left
    (w.strict F.hm (elliptic_convex hc hk) (elliptic_cont k)
      (fun _ _ => integral_nonneg fun _ => Real.sqrt_nonneg _) (elliptic_positive hk) hi) (c_pos 1)

end Stacks.Stretch
end
