-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.MicroNormalForm

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Packets Stacks.Billiard Metric
open scoped ContDiff RealInnerProductSpace FourierTransform
namespace Stacks.Micro
variable {d : ℕ} {E : Set (Euc d)} {r C : ℝ}
    {A R : ℕ → ℝ} {μ : Measure (Phase d)} {ν : Measure (Impact d)}
    {P Q : ℕ → (ℝ → ℝ) → ℝ → ℝ}
    {F : MovingFrame d} {g q : ℕ → ℝ → Euc d → ℂ} {φ : ℕ → ℕ}

variable {I : Finset ℕ} {L : ℕ → ℝ} {u z : ℕ → Euc d → ℝ}
    {v w : Euc d → ℝ} {a M : ℝ} {ψ : ℝ → ℝ} {σ : Measure (Euc d)}

/-- Each observation is taken on the very same solution, including
the inward normal derivatives of both of its real components. -/
def Observed (F : MovingFrame d) (E : Set (Euc d)) (r C : ℝ) (R : ℕ → ℝ)
    (g q : ℕ → ℝ → Euc d → ℂ) (P Q : ℕ → (ℝ → ℝ) → ℝ → ℝ) :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ j in atTop,
    ∃ (W : Expansion (F.e j '' E) (r+2) (2*π*R j) C) (T : NormalData W M),
      g j = W.fieldAt ∧ q j = W.source ∧ P j = W.temporalMajorant ∧ Q j = T.observation

theorem Observed.transfer (h : Observed F E r C R g q P Q) (hr : Tendsto R atTop atTop)
    (hφ : StrictMono φ) {t τ : ℝ} (hv : Visible (Q ∘ φ) t τ) :
    Visible (P ∘ φ) t τ := by
  obtain ⟨M,hM,hw⟩ := h
  intro ψ hψ h₁ δ hδ
  obtain ⟨c,hc,hh⟩ := hv ψ hψ h₁ δ hδ
  let K := 2*(1+2*M)
  have hk : 0 < K := by unfold K; positivity
  refine ⟨c/K,div_pos hc hk,?_⟩
  filter_upwards [hh,hφ.tendsto_atTop.eventually hw,
    ((hr.const_mul_atTop (by positivity : 0 < 2*π)).comp hφ.tendsto_atTop).eventually_ge_atTop 1]
    with j hj he ha
  obtain ⟨W,T,_,_,hp,hq⟩ := he
  have hi : IntegrableOn (W.temporalMajorant ψ) (ball τ δ) :=
    ((cont_majorant W hψ).continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall
  rw [Function.comp_apply,hp,div_le_iff₀' hk,← integral_const_mul]
  refine hj.trans ((le_abs_self _).trans ?_)
  rw [← Real.norm_eq_abs,Function.comp_apply,hq]
  refine norm_integral_le_of_norm_le (hi.const_mul K) (.of_forall fun s => ?_)
  rw [Real.norm_of_nonneg (T.observation_nonneg ha ψ s)]
  exact (T.observation_bound ha hψ s).trans
    ((mul_le_mul_of_nonneg_left (T.readings.bound hM ha ψ s) zero_le_two).trans_eq
      (mul_assoc _ _ _).symm)

variable {ρ : Measure (Phase d)} {mix : (Phase d → ℝ) → ℝ}

theorem Defect.measuredTrace (h : Defect E μ ρ ν (Q ∘ φ) mix) (ht : CharTest μ)
    (he : Generates F E r C R g q P) (hr : Tendsto R atTop atTop) (hc : 0 ≤ C)
    (hs : Observed F E r C R g q P Q) (hφ : StrictMono φ) : WeakData E μ ν (P ∘ φ) mix := by
  have hz (z) (ha : z ∈ ρ.support) : z.2 ≠ 0 := by
    have hv := h.boundary.visible continuous_fst.fst continuous_snd z ha
    have hb := (hs.transfer hr hφ hv).shell (he.thin hr hc hφ)
    exact abs_pos.mp (lt_of_lt_of_le (by norm_num) hb.1)
  have hw := h.weak ht hz
  exact ⟨hw.finite,hw.wallFinite,hw.base,hw.tests,fun _ hu =>
    hs.transfer hr hφ (hw.timeInterior _ hu),fun _ hu =>
    hs.transfer hr hφ (hw.timeWall _ hu),hw.lift,hw.transport⟩

end Stacks.Micro
