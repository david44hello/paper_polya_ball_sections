-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PacketMean

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Metric
namespace Stacks.Packets
variable {d : ℕ} {V : ℕ → Euc d → ℝ} {r : ℕ → ℝ} {h ψ : ℕ → Euc d → ℝ} {B K R : ℝ}

/-- The varying spatial cutoff need only be uniformly Lipschitz. -/
structure Tests (ψ : ℕ → Euc d → ℝ) (R : ℝ) : Prop where
  continuous : ∀ j, Continuous (ψ j)
  bound : ∀ j c, |ψ j c| ≤ 1
  support : ∀ j, tsupport (ψ j) ⊆ closedBall 0 R
  smooth : ∃ K : ℝ, 0 ≤ K ∧ ∀ j x y, |ψ j x - ψ j y| ≤ K*dist x y

theorem LocalZero.test (H : LocalZero V h R) (hV : Focus r V) (hψ : Tests ψ R)
    {L : ℝ} (hb : ∀ᶠ j in atTop, Integrable (h j) ∧ (∀ᵐ x, |h j x| ≤ B) ∧
      (∫ x, |h j x|) ≤ L) :
    Tendsto (fun j => ∫ x, ψ j x * h j x) atTop (𝓝 0) := by
  obtain ⟨K,hK,hk⟩ := hψ.smooth
  have ht := (hV.small.const_mul K).mul_const L
  rw [mul_zero,zero_mul] at ht
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have he' := half_pos he
  have hh := H.global hV (hb.mono fun _ hj => ⟨hj.1,hj.2.1⟩) _ he'
  obtain ⟨n,hn,ha⟩ := (hh.and (ht.eventually (gt_mem_nhds he'))).exists
  filter_upwards [hn,hb] with j hj hm
  rw [Real.dist_eq,sub_zero]
  have hs : |(∫ x, ψ j x * h j x) - ∫ c, ψ j c * average (V n) (h j) c| ≤ K*r n * (∫ x, |h j x|) :=
    spatial_error (hV.test n) (hV.support n) (hV.norm n) (hV.pos n)
      hm.1 hm.2.1 (hψ.continuous j) (hk j) (hψ.support j) hK
  have hl := (bound_average hV hm.1 (hψ.support j) (hψ.bound j) n).trans hj
  have h₁ := hs.trans_lt ((mul_le_mul_of_nonneg_left hm.2.2
    (mul_nonneg hK (hV.pos n).le)).trans_lt ha)
  linarith only [hl,h₁,abs_sub_abs_le_abs_sub (∫ x, ψ j x * h j x)
    (∫ c, ψ j c * average (V n) (h j) c)]

end Stacks.Packets
