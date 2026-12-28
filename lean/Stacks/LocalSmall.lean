-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.LocalFacet

@[expose] public noncomputable section

open Drum Set MeasureTheory Filter Topology
namespace Stacks.LocalCount
variable {d : ℕ} {k r : ℝ}

def cost (d : ℕ) (b M : ℝ) :=
  (constant d + Stretch.c d) * unitBallVol d * b + Stretch.c (d-1) / 4 * M

theorem coarse (hd : 1 ≤ d) (hk : 0 < k) (hr : 0 < r) {b M T V A : ℝ}
    (hb : k*r ≤ b) (ht : 0 ≤ T) (hv : 0 ≤ V) (ha : 0 ≤ A)
    (hT : T ≤ constant d * k^d * (r^d * unitBallVol d))
    (hV : V ≤ r^d * unitBallVol d) (hA : A ≤ M * r^(d-1)) :
    |(T - Stretch.c d * k^d * V + Stretch.c (d-1) / 4 * k^(d-1) * A) / (k*r)^(d-1)| ≤
      cost d b M := by
  have hp := pow_pos (mul_pos hk hr) (d-1)
  have hc := Stretch.c_pos d
  have hl := Stretch.c_pos (d-1)
  have h₁ := mul_le_mul_of_nonneg_left hV (mul_pos hc (pow_pos hk d)).le
  have h₂ := mul_le_mul_of_nonneg_left hA (mul_pos (div_pos hl (by norm_num : (0:ℝ)<4)) (pow_pos hk (d-1))).le
  have h₃ := mul_le_mul_of_nonneg_right hb hp.le
  rw [← pow_succ',Nat.sub_add_cancel hd,mul_pow,mul_pow] at h₃
  have ht' := mul_le_mul_of_nonneg_left h₃
    (mul_nonneg (add_pos (constant_pos d) hc).le (show 0 ≤ unitBallVol d from ENNReal.toReal_nonneg))
  rw [abs_div,abs_of_pos hp,div_le_iff₀ hp,mul_pow,cost]
  have he : |T - Stretch.c d * k^d * V + Stretch.c (d-1) / 4 * k^(d-1) * A| ≤
      T + Stretch.c d * k^d * V + Stretch.c (d-1) / 4 * k^(d-1) * A := by
    rw [abs_le]
    constructor <;> linarith [mul_nonneg (mul_pos hc (pow_pos hk d)).le hv,
      mul_nonneg (mul_pos (div_pos hl (by norm_num : (0:ℝ) < 4)) (pow_pos hk (d-1))).le ha]
  exact he.trans (by linarith only [hT,h₁,h₂,ht'])

end Stacks.LocalCount

namespace Stacks.Stretch.Grid
open LocalCount
variable {d : ℕ} {x : Test d} {L G C σ : ℝ} (Q : Grid x L G C σ)

theorem small_error (i : Fin Q.frame.net.n) {b : ℝ} (hb : x.k * Q.frame.radius i ≤ b) :
    |Q.frame.localError i / (x.k * Q.frame.radius i)^(d-1)| ≤
      LocalCount.cost d b (unitBallVol (d-1) * unitWall (d-1)) := by
  have hs := Q.frame.partition.support i
  have he : Q.frame.partition.trace i = ∫ z, (Q.frame.net.ψ i z)^2 * Q.frame.spec.ρ z :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (s := x.D)
      (f := fun z => (Q.frame.net.ψ i z)^2 * Q.frame.spec.ρ z)
      (fun z hz => by rw [Q.frame.spec.off z hz,mul_zero])
  have hh := Q.frame.net.bound i
  have hr := Q.frame.radius_pos i
  refine coarse (by have := x.hd;omega) x.hk hr hb ?_ ?_ ?_ ?_ ?_ (Q.wall i)
  · rw [he]
    exact integral_nonneg fun z => mul_nonneg (sq_nonneg _) (Q.frame.spec.nonneg z)
  · exact integral_nonneg fun _ => sq_nonneg _
  · exact mul_nonneg (div_nonneg ENNReal.toReal_nonneg (by positivity))
      (integral_nonneg fun _ => sq_nonneg _)
  · rw [he]
    exact weighted Q.frame.spec x.hk hh (Q.frame.net.modes _ _) hr hs
  exact bulk x.domain.2.1 (Q.frame.net.smooth i).continuous hh hr hs

end Stacks.Stretch.Grid

namespace Stacks.Polytope.Sample
open LocalCount
variable {d M : ℕ} {P : Body d M} {k R : ℝ} (Q : Sample P k R)

theorem small_error (i : Fin Q.net.n) {b : ℝ} (hb : k * Q.patches.g i ≤ b) :
    |Q.patches.error i / (k * Q.patches.g i)^(d-1)| ≤
      LocalCount.cost d b (M * unitBallVol (d-1)) := by
  have hh := Q.net.bound i
  have hr := Q.patches.positive i
  have hs := Q.support i
  unfold Patches.error
  refine coarse (by have := Q.H.x.hd;omega) Q.H.k_pos hr hb
    (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
    (integral_nonneg fun _ => sq_nonneg _) ?_
    (bulk P.bounded (Q.net.smooth i).continuous hh hr hs) ?_
  · change (∫ z, Q.net.ψ i z ^ 2 ∂Q.spec.diagonal) ≤ _
    rw [LocalCount.diagonal Q.spec]
    exact weighted Q.spec Q.H.k_pos hh (Q.net.modes _ _) hr hs
  exact (Q.wall_bound i).trans_eq (by ring)

end Stacks.Polytope.Sample
