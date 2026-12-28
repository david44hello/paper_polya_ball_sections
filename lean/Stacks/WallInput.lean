-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.WallTrace
public import Stacks.WallIntegral
public import Stacks.WaveMass
public import Stacks.LocalSmall

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Stacks.WallCos Stacks.Edges
open scoped ContDiff

namespace Stacks.Polytope
variable {d M : ℕ} {P : Body (d+1) M} {k R b : ℝ}

namespace Sample.Window
variable {Q : Sample P k R} {i : Fin Q.net.n} (A : Q.Window i)

def V := ∫ t in Ioi 0, A.W t

theorem volume_bound : A.V ≤ 5^(d+1)*unitBallVol (d+1) := by
  have h := LocalCount.bulk (U := P.region) P.bounded (Q.net.smooth i).continuous (Q.net.bound i)
    (mul_pos (by norm_num : (0 : ℝ)<5) (Q.radius_pos i)) (Q.net.support i)
  rw [A.bulk, mul_pow, mul_comm ((5:ℝ)^(d+1)),mul_assoc] at h
  exact le_of_mul_le_mul_left h (pow_pos (Q.radius_pos i) _)

def Matched (T : ℝ) :=
  Agree (Q.spec.frequencies (Q.net.ψ i) (Q.radius i)) (weight A.F A.V A.W) T

theorem local_estimate (B : Edges.Band) (hb : 0 < b) (hl : 1 ≤ b*(k * Q.radius i))
    (hw : ContDiff ℝ ∞ A.W) (hs : HasCompactSupport A.W) (h : A.Matched (B.R*b)) :
    |Q.patches.error i| ≤
      (price B (d+1) b * (2*A.V/(2*Real.pi)^(d+1)) + penalty d * cost A.W / (k * Q.radius i))
      * (k * Q.radius i)^d := by
  have hk := Q.H.k_pos
  have hr := Q.radius_pos i
  have hd : 1 ≤ d := by have := Q.H.x.hd; omega
  have ht := half_space B hd A.F (mul_pos hk hr) hb hl hw hs A.W_nonneg rfl h
  rw [Q.spec.frequency_trace _ hk.le hr (Q.net.smooth i).continuous (Q.net.bound i)] at ht
  have he : Q.patches.error i = (∫ z, Q.net.ψ i z^2 * Q.spec.ρ z) -
      Stretch.c (d+1) * (k * Q.radius i)^(d+1) * A.V +
      Stretch.c d / 4 * (k * Q.radius i)^d * A.W 0 := by
    change (∫ z, Q.net.ψ i z^2 ∂Q.spec.diagonal) - Stretch.c (d+1) * k^(d+1) *
      (∫ z in P.region, Q.net.ψ i z^2) + Stretch.c d / 4 * k^d *
      (∫ z, Q.net.ψ i z^2 ∂Q.μ) = _
    rw [LocalCount.diagonal,A.bulk,A.surface hw.continuous,V,mul_pow,mul_pow]
    ring
  rw [he]
  exact ht

end Sample.Window

/-- The remaining propagation input for the rough polytope estimate.
Only equality on a fixed short time interval in radius units is asked.
Its test functions have Fourier support measured in cycles. -/
def FlatPropagation (d : ℕ) : Prop :=
  ∃ T : ℝ, 0 < T ∧ ∀ {M : ℕ} {P : Body (d+1) M} {k R : ℝ}
    (Q : Sample P k R) (i : Fin Q.net.n) (A : Q.Window i), A.Matched T

end Stacks.Polytope
