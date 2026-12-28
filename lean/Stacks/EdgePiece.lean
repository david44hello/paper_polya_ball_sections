-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.EdgeFar

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

namespace Stacks.Edges

variable {n : ℕ} {b A : ℝ} {q : ℕ → ℝ} {B : Band}

def gap (f : ℝ → ℝ) (μ ν : Measure ℝ) := (∫ s, f s ∂μ) - ∫ s, f s ∂ν

/-- One phase-space piece in a two-time comparison. The free density
need only have the improved upper bound close to the two endpoints. -/
structure Piece (B : Band) (n : ℕ) (q : ℕ → ℝ) (b A : ℝ) where
  actual : ℕ → Measure ℝ
  w : ℕ → ℝ → ℝ
  measurable : ∀ j, Measurable (w j)
  positive : ∀ j s, 0 ≤ w j s
  coarse : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j in atTop, ∀ s, w j s ≤ C * |s|^n
  near : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in atTop, ∀ s, abs (|s| - q j) ≤ δ*q j →
    w j s ≤ A * (q j)^n
  valid : ∀ᶠ j in atTop, B.K.Valid b (q j) (actual j) ∧ B.K.Valid b (q j) (density (w j))
  smooth : Tendsto (fun j => gap (B.K.smooth b (q j)) (actual j) (density (w j)) / (q j)^n)
      atTop (𝓝 0)
  edge : Tendsto (fun j => gap (B.K.envelope b (q j)) (actual j) (density (w j)) / (q j)^n)
      atTop (𝓝 0)

namespace Piece
variable (P : Piece B n q b A)

def relative (j : ℕ) :=
  ((P.actual j).real (Icc (-(q j)) (q j)) -
    (density (P.w j)).real (Icc (-(q j)) (q j))) / (q j)^n

theorem estimate (hq : Tendsto q atTop atTop) (hb : 0 < b) (ha : 0 < A)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ j in atTop, |P.relative j| ≤ 4 * B.weight (n+1) * (A/b) + ε := by
  obtain ⟨C,hc,hC⟩ := P.coarse
  obtain ⟨δ,hd,hδ⟩ := P.near
  filter_upwards [far_enough hb ha hd hq C,hC,hδ,P.valid,
    Metric.tendsto_nhds.mp P.smooth (ε/2) (half_pos he),
    Metric.tendsto_nhds.mp P.edge (ε/2) (half_pos he)] with j hj h₁ h₂ hv h₃ h₄
  obtain ⟨hk,hl,ht⟩ := hj
  have hp := pow_pos hk n
  have hs := local_surround hk hb hl ha hc ht h₁ h₂
  have hdens := (B.envelope_weight hb (P.measurable j) (P.positive j) hs).2
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos hp,div_lt_iff₀ hp] at h₃ h₄
  have hh := Kernel.compare hk.le hb hv.1 hv.2 h₃.le ((le_abs_self _).trans h₄.le) hdens
  rw [relative,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  exact hh.trans_eq (by ring)

end Piece
end Stacks.Edges
