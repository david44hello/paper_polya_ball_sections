-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.MicroMarkov

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Packets Metric
open scoped ContDiff RealInnerProductSpace FourierTransform
namespace Stacks.Micro
variable {d : ℕ} {K : Set (Euc d)} {w : Euc d} {a b : ℝ} {R : ℕ → ℝ}
    {g : ℕ → ℝ → Euc d → ℂ} {v : Euc d → ℝ}
variable {μ : Measure (Point d)}

theorem spatial_gap (hv : v ∈ testFunctions univ)
    (h : ∀ t ∈ timesAway a b, ∀ x ∈ tsupport v, (t,x,w) ∉ μ.support) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ (ψ : ℝ → ℝ) (β : Euc d → ℝ),
      Weight ψ ∧ Weight β ∧ (∀ t ∈ timesAway a b, ψ t = 1) ∧
      (∀ p ∈ closedBall w δ, β p = 1) ∧ (∫ z, ψ z.1 * β z.2.2 * v z.2.1 ^ 2 ∂μ) = 0 := by
  let K := timesAway a b ×ˢ (tsupport v ×ˢ {w})
  have hk : IsCompact K := (times_compact _ _).prod (hv.2.1.isCompact.prod isCompact_singleton)
  have he : K ⊆ μ.supportᶜ := by
    rintro ⟨t,x,p⟩ ⟨ht,hx,hp⟩
    change p = w at hp
    subst p
    exact h t ht x hx
  obtain ⟨r,hr,hh⟩ := hk.exists_thickening_subset_open μ.isClosed_support.isOpen_compl he
  obtain ⟨ψ,hψ,h₁,hs⟩ := make_weight (times_compact a b) isOpen_thickening (self_subset_thickening hr _)
  obtain ⟨β,hβ,h₂,hb⟩ := make_weight (isCompact_closedBall w (r/2)) isOpen_ball
    (closedBall_subset_ball (half_lt_self hr))
  refine ⟨r/2,half_pos hr,ψ,β,hψ,hβ,h₁,h₂,?_⟩
  apply integral_eq_zero_of_ae
  filter_upwards [μ.support_mem_ae] with z hz
  by_cases hψ' : ψ z.1 = 0
  · simp [hψ']
  by_cases hβ' : β z.2.2 = 0
  · simp [hβ']
  by_cases hv' : v z.2.1 = 0
  · simp [hv']
  obtain ⟨t,ht,hd⟩ := mem_thickening_iff.mp (hs (subset_tsupport _ hψ'))
  have hu : (t,z.2.1,w) ∈ K := ⟨ht,subset_tsupport _ hv',rfl⟩
  have hp := mem_ball.mp (hb (subset_tsupport _ hβ'))
  have hl : dist z (t,z.2.1,w) < r := by
    rw [Prod.dist_eq,Prod.dist_eq,dist_self]
    exact max_lt hd (max_lt hr hp)
  exact (hh (mem_thickening_iff.mpr ⟨_,hu,hl⟩) hz).elim

theorem Measured.detects (h : Measured g R μ) (hr : Tendsto R atTop atTop) :
    Detects g R μ.support := by
  refine ⟨fun _ _ hz _ hδ => h.space hz hδ,fun _ _ hz _ hδ => h.freq hr hz hδ,?_⟩
  intro v hv p a b he
  obtain ⟨δ,hδ,ψ,β,hψ,hβ,h₁,h₂,h₀⟩ := spatial_gap hv he
  obtain ⟨hi,_,hI,hL⟩ := h.localize ψ hψ β hβ v hv
  rw [h₀] at hL
  refine ⟨δ,hδ,dominated_measure hI hL (fun j t => ?_) ?_⟩
  · exact mul_nonneg (hψ.2.2 t).1 (integral_nonneg fun ξ =>
      mul_nonneg (hβ.2.2 _).1 (sq_nonneg _))
  filter_upwards [hi,hr.eventually_gt_atTop 0] with j hj hl t ht
  rw [h₁ t ht,one_mul]
  exact scan_le hβ hl h₂ (hj t)

end Stacks.Micro
