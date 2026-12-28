-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.MicroPositive

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Packets Metric
open scoped ContDiff RealInnerProductSpace FourierTransform
namespace Stacks.Micro
variable {d : ℕ} {K : Set (Euc d)} {w : Euc d} {a b : ℝ} {R : ℕ → ℝ}
    {g : ℕ → ℝ → Euc d → ℂ} {v : Euc d → ℝ}
variable {μ : Measure (Point d)}

theorem point_weight {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] (x : X) {a : ℝ} (ha : 0 < a) :
    ∃ f : X → ℝ, Weight f ∧ f x = 1 ∧ tsupport f ⊆ ball x a := by
  obtain ⟨f,hf,h₁,hs⟩ := make_weight (isCompact_singleton (x := x)) isOpen_ball
    (singleton_subset_iff.mpr (mem_ball_self ha))
  exact ⟨f,hf,h₁ _ rfl,hs⟩

theorem Measured.space (h : Measured g R μ) {x p : Euc d}
    (hz : (0,x,p) ∈ μ.support) {δ : ℝ} (hδ : 0 < δ) :
    ¬ NearZero (fun j t => ∫ y in ball x δ, ‖g j t y‖^2) := by
  rintro ⟨a,ha,u,hu,he⟩
  obtain ⟨ψ,hψ,h₀,hs⟩ := point_weight (0:ℝ) ha
  obtain ⟨χ,hχ,h₁,hx⟩ := point_weight x hδ
  have ht := h.position ψ hψ χ hχ
  have hp := ht.positive ((hψ.1.continuous.comp continuous_fst).mul
    (hχ.1.continuous.comp continuous_snd.fst)) (fun _ =>
      mul_nonneg (hψ.2.2 _).1 (hχ.2.2 _).1) hz (by simp [h₀,h₁])
  refine quiet_contradiction (a := a) ht hp hu ?_
  filter_upwards [he,h.norms] with j hj hn t
  apply weight_bound hψ hs (integral_nonneg
    (fun y => mul_nonneg (hχ.2.2 y).1 (sq_nonneg _)))
  intro h'
  exact (test_le (hn t).1 (fun y => sq_nonneg _) hχ.2.2 measurableSet_ball
    (fun y hy => image_eq_zero_of_notMem_tsupport (fun hh => hy (hx hh)))).trans (hj t h')

theorem packet_ball {δ l : ℝ} (hl : 0 < l) (w ξ : Euc d) :
    l⁻¹ • ξ ∈ ball w δ ↔ ξ ∈ ball (l • w) (l*δ) := by
  have he : dist ξ (l • w) = l * dist (l⁻¹ • ξ) w := by
    rw [dist_eq_norm,dist_eq_norm]
    exact (show ‖ξ - l • w‖ = ‖l • (l⁻¹ • ξ - w)‖ by rw [smul_sub,smul_inv_smul₀ hl.ne']).trans
      (by rw [norm_smul,Real.norm_of_nonneg hl.le])
  rw [mem_ball,mem_ball,he,mul_lt_mul_iff_right₀ hl]

theorem Measured.freq (h : Measured g R μ) (hr : Tendsto R atTop atTop) {x p : Euc d}
    (hz : (0,x,p) ∈ μ.support) {δ : ℝ} (hδ : 0 < δ) :
    ¬ NearZero (fun j t => ∫ ξ in ball (R j • p) (R j * δ), ‖𝓕 (g j t) ξ‖^2) := by
  rintro ⟨a,ha,u,hu,he⟩
  obtain ⟨ψ,hψ,h₀,hs⟩ := point_weight (0:ℝ) ha
  obtain ⟨β,hβ,h₁,hp⟩ := point_weight p hδ
  have ht := h.momentum ψ hψ β hβ
  have hh := ht.positive ((hψ.1.continuous.comp continuous_fst).mul
    (hβ.1.continuous.comp continuous_snd.snd)) (fun _ =>
      mul_nonneg (hψ.2.2 _).1 (hβ.2.2 _).1) hz (by simp [h₀,h₁])
  refine quiet_contradiction (a := a) ht hh hu ?_
  filter_upwards [he,h.norms,hr.eventually_gt_atTop 0] with j hj hn hl t
  apply weight_bound hψ hs (integral_nonneg
    (fun ξ => mul_nonneg (hβ.2.2 _).1 (sq_nonneg _)))
  intro h'
  refine le_trans (test_le (hn t).2 (fun ξ => sq_nonneg _)
    (β := fun ξ => β ((R j)⁻¹ • ξ)) (fun ξ => hβ.2.2 _) measurableSet_ball ?_) (hj t h')
  exact fun ξ hξ => image_eq_zero_of_notMem_tsupport
    (fun hh => hξ ((packet_ball hl p ξ).mp (hp hh)))

end Stacks.Micro
