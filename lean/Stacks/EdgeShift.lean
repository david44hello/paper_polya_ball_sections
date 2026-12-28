-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.EdgeLoss
public import Stacks.MirrorPropagation

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Slabs Stacks.WallCos Stacks.Edges
open scoped ENNReal RealInnerProductSpace
namespace Stacks.Polytope.Sample.Window
variable {d M : ℕ} {P : Body (d+1) M} {k R : ℝ} {Q : Sample P k R} {i : Fin Q.net.n}
  (A : Q.Window i)

open Stacks.Edges.Band

def compare (h : ℝ → ℝ) :=
  loss (measured Q i) (weight A.F A.V A.W) (edges h (q Q i)) / (q Q i)^d

def referenceBound (d : ℕ) :=
  (2 * (5^(d+1) * unitBallVol (d+1))) / (2*π)^(d+1)

theorem bound_weight (ξ : Euc (d+1)) : |weight A.F A.V A.W ξ| ≤ referenceBound d := by
  refine (weight_bound _ A.regular.1.continuous A.regular.2 A.W_nonneg
    (show (∫ t in Ioi 0, A.W t) = A.V from rfl) ξ).trans ?_
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left A.volume_bound zero_le_two)
    (by positivity)

theorem tests {T : ℝ} {f : ℝ → ℝ} (hf : Edges.Test f T) (hr : Rapid f) :
    Integrable f (measured Q i) :=
  Q.spec.spectral_integrable (Q.net.smooth i).continuous (Q.net.bound i)
    (LocalCount.summable_mode Q.spec (Q.radius_pos i) (hf.decay hr)) hf.even

theorem compare_bound (B : Edges.Band) {b T : ℝ} (hb : 0 < b) (ht : b ≤ T)
    (he : B.R*b = duration d) (h₁ : 1 ≤ b*q Q i) :
    |A.difference| ≤ |A.compare (B.tailProfile b T)| + |A.compare (B.guardProfile T)| +
      price B (d+1) T * referenceBound d := by
  have hp := hb.trans_le ht
  have hq := q_pos Q i
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_right ht hq.le)
  have hs : A.Matched (B.R*b) := by rw [he];exact A.measured_agreement A.all_balls
  have hv : B.K.Valid T (q Q i) (measured Q i) :=
    ⟨tests (B.smooth_test hq.le hp) (B.rapid_smooth hq hp h₂),
      tests (B.envelope_test hp _) (B.rapid_envelope hq hp h₂)⟩
  have h := B.sharpen (by omega) hq hb ht h₁ A.plane.1 A.bound_weight hs hv
  have hx := pow_pos hq d
  rw [Nat.add_sub_cancel,B.change_eq,B.envelope_eq] at h
  rw [difference,reference,radial_value A.plane.1 A.plane.2 hq,abs_div,abs_of_pos hx,
    compare,compare,abs_div,abs_div,abs_of_pos hx,div_le_iff₀ hx,add_mul,add_mul,
    div_mul_cancel₀ _ hx.ne',div_mul_cancel₀ _ hx.ne']
  exact h

end Stacks.Polytope.Sample.Window
