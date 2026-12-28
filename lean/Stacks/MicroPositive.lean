-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.MicroMeasured

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Packets Metric
open scoped ContDiff RealInnerProductSpace FourierTransform
namespace Stacks.Micro
variable {d : ℕ} {K : Set (Euc d)} {w : Euc d} {a b : ℝ} {R : ℕ → ℝ}
    {g : ℕ → ℝ → Euc d → ℂ} {v : Euc d → ℝ}
variable {μ : Measure (Point d)}

theorem Accounts.positive {F : Point d → ℝ} {f : ℕ → ℝ → ℝ}
    (h : Accounts μ F f) (hc : Continuous F) (hn : ∀ z, 0 ≤ F z)
    {z : Point d} (hz : z ∈ μ.support) (hp : 0 < F z) :
    0 < ∫ y, F y ∂μ := by
  rw [integral_pos_iff_support_of_nonneg hn h.1]
  exact (Measure.mem_support_iff_forall z).mp hz _
    (hc.continuousAt.eventually (lt_mem_nhds hp) |>.mono fun _ he => he.ne')

theorem quiet_contradiction {F : Point d → ℝ} {f : ℕ → ℝ → ℝ}
    (h : Accounts μ F f) (hp : 0 < ∫ y, F y ∂μ)
    {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0))
    (he : ∀ᶠ j in atTop, ∀ s : ℝ, f j s ≤ (ball (0:ℝ) a).indicator (fun _ => u j) s) :
    False := by
  have hi := hu.const_mul (volume.real (ball (0:ℝ) a))
  rw [mul_zero] at hi
  apply hp.not_ge
  refine le_of_tendsto_of_tendsto h.2.2 hi ?_
  filter_upwards [h.2.1,he] with j hj he'
  have hh : IntegrableOn (fun _ : ℝ => u j) (ball (0:ℝ) a) :=
    integrableOn_const isBounded_ball.measure_lt_top.ne
  have hm := integral_mono hj (hh.integrable_indicator measurableSet_ball) he'
  rwa [integral_indicator measurableSet_ball,setIntegral_const,smul_eq_mul] at hm

theorem weight_bound {ψ : ℝ → ℝ} (hψ : Weight ψ) (hs : tsupport ψ ⊆ ball 0 a)
    {t m c : ℝ} (hp : 0 ≤ m) (he : |t| < a → m ≤ c) :
    ψ t * m ≤ (ball (0:ℝ) a).indicator (fun _ => c) t := by
  by_cases ht : t ∈ ball (0:ℝ) a
  · rw [indicator_of_mem ht]
    exact (mul_le_of_le_one_left hp (hψ.2.2 _).2).trans (he (mem_ball_zero_iff.mp ht))
  rw [indicator_of_notMem ht,image_eq_zero_of_notMem_tsupport (fun h => ht (hs h)),zero_mul]

theorem test_le {f β : Euc d → ℝ} (hf : Integrable f) (hp : ∀ x, 0 ≤ f x)
    (hb : ∀ x, β x ∈ Icc (0:ℝ) 1) (hk : MeasurableSet K) (hs : ∀ x ∉ K, β x = 0) :
    (∫ x, β x * f x) ≤ ∫ x in K, f x := by
  rw [← integral_indicator hk]
  refine integral_mono_of_nonneg (.of_forall fun x => mul_nonneg (hb x).1 (hp x))
    (hf.indicator hk) (.of_forall fun x => ?_)
  by_cases hx : x ∈ K
  · rw [indicator_of_mem hx]
    exact mul_le_of_le_one_left (hp _) (hb x).2
  simp only [indicator_of_notMem hx,hs x hx,zero_mul,le_refl]

end Stacks.Micro
