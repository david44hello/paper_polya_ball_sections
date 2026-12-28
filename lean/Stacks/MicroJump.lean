-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.MicroControlled

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Packets Stacks.Billiard Metric
open scoped ContDiff RealInnerProductSpace FourierTransform
namespace Stacks.Micro
variable {d : ℕ} {E : Set (Euc d)} {r C : ℝ}
    {A R : ℕ → ℝ} {μ : Measure (Phase d)} {ν : Measure (Impact d)}
    {P Q : ℕ → (ℝ → ℝ) → ℝ → ℝ}
    {F : MovingFrame d} {g q : ℕ → ℝ → Euc d → ℂ} {φ : ℕ → ℕ}

def SourceBound (q : ℝ → Euc d → ℂ) (B : ℝ) :=
  ∀ t, (∫ x, ‖q t x‖^2) ≤ B^2

theorem Expansion.source_bound {A : ℝ} (W : Expansion E r A C)
    (hb : W.bounded) (hc : 0 ≤ C) :
    SourceBound W.source (Real.sqrt (2*C) * A) := by
  intro t
  let c := fun i => Real.cos (W.L i*t)
  have hi : MemLp (oscillate W.I W.L W.f t) 2 := linear_lp c W.realPart.source
  have hj : MemLp (oscillate W.I W.L W.h t) 2 := linear_lp c W.imagPart.source
  rw [source,pair_mass hi hj,mul_pow,Real.sq_sqrt (by positivity : 0 ≤ 2*C)]
  linarith only [hb.1.source t,hb.2.source t]

/-- Pair the scaled equation with a compact symbol and the wave.
The first pairing is with the physical source (the negative sign
comes from the elliptic convention). The second is with the scaled
Neumann trace times the surface delta, before the last factor of h.
Use exponent 3/4 in the negative Sobolev estimate. -/
def PrincipalPairing (μ : Measure (Phase d)) (A : ℕ → ℝ)
    (q : ℕ → ℝ → Euc d → ℂ) :=
  ∀ f : Phase d → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
    ∃ (V W : ℕ → ℝ) (M : ℝ), 0 ≤ M ∧
      (∀ᶠ j in atTop, (∀ B : ℝ, 0 ≤ B → SourceBound (q j) B → ‖V j‖ ≤ M*B) ∧
        ‖W j‖ ≤ M * (A j) ^ (3/4:ℝ)) ∧
      Tendsto (fun j => -V j/(A j)^2 - W j/A j) atTop (𝓝 (∫ z, f z * symbol z ∂μ))

theorem jump_decay {V W : ℕ → ℝ} {M N : ℝ} (ha : Tendsto A atTop atTop)
    (hb : ∀ᶠ j in atTop, ‖V j‖ ≤ N * A j ∧ ‖W j‖ ≤ M * (A j) ^ (3/4:ℝ)) :
    Tendsto (fun j => -V j/(A j)^2 - W j/A j) atTop (𝓝 0) := by
  have hv : Tendsto (fun j => -V j/(A j)^2) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (show Tendsto (fun j => N / A j) atTop (𝓝 0) from
      tendsto_const_nhds.div_atTop ha)
    filter_upwards [hb,ha.eventually_gt_atTop 0] with j hj hu
    rw [norm_div,norm_neg,norm_pow,Real.norm_of_nonneg hu.le]
    exact (div_le_div_of_nonneg_right hj.1 (sq_nonneg _)).trans_eq (by field_simp)
  have hw : Tendsto (fun j => W j/A j) atTop (𝓝 0) := by
    have hh := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp ha
    refine squeeze_zero_norm' ?_ (show Tendsto (fun j => M / A j ^ (1/4:ℝ)) atTop (𝓝 0)
      from tendsto_const_nhds.div_atTop hh)
    filter_upwards [hb,ha.eventually_gt_atTop 0] with j hj hu
    rw [norm_div,Real.norm_of_nonneg hu.le]
    refine (div_le_div_of_nonneg_right hj.2 hu.le).trans_eq ?_
    rw [div_eq_div_iff hu.ne' (by positivity),mul_assoc,← Real.rpow_add hu,
      show (3/4:ℝ)+1/4 = 1 by norm_num, Real.rpow_one]
  simpa only [sub_zero] using hv.sub hw

theorem PrincipalPairing.tests (h : PrincipalPairing μ (fun j => 2*π*R (φ j)) (q ∘ φ))
    (hφ : StrictMono φ) (hR : Tendsto R atTop atTop) (hc : 0 ≤ C)
    (hs : ControlledInput F E r C R g q P) : CharTest μ := by
  intro f hf hk
  obtain ⟨V,W,M,_,hb,ht⟩ := h f hf hk
  have ha := (hR.const_mul_atTop (by positivity : 0 < 2*π)).comp hφ.tendsto_atTop
  refine tendsto_nhds_unique ht (jump_decay (N := M*Real.sqrt (2*C)) (M := M) ha ?_)
  filter_upwards [hb,hφ.tendsto_atTop.eventually hs,ha.eventually_gt_atTop 0] with j hj he hu
  obtain ⟨U,_,hq,_,hc'⟩ := he
  change 0 < 2*π*R (φ j) at hu
  refine ⟨?_,hj.2⟩
  rw [mul_assoc]
  apply hj.1 _ (mul_nonneg (Real.sqrt_nonneg _) hu.le)
  rw [Function.comp_apply,hq]
  exact U.source_bound hc' hc

end Stacks.Micro
