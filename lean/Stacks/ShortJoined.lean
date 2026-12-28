-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.ShortPhysical

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Stacks.Stretch Stacks.LocalCount
namespace Stacks.Short
variable {d : ℕ} {x : ℕ → Stretch.Test d} {U : Stretch.Domain d} (A : Atlas x U)

theorem with_wall {j : ℕ} {i : Fin (A.P j).n} {C : ℝ}
    (h : |deficit (patch A j i).spectrum (patch A j i).ψ| ≤
      C * ((patch A j i).k * (patch A j i).r)^(d-1)) :
    |A.relative j i| ≤ C + c (d-1) / 4 * (unitBallVol (d-1) * unitWall (d-1)) := by
  let Q := A.grid j
  have hr := Q.frame.radius_pos i
  have hk := (x j).hk
  have hp := pow_pos (mul_pos hk hr) (d-1)
  have he : 0 ≤ Q.frame.partition.wallMass i :=
    mul_nonneg (div_nonneg ENNReal.toReal_nonneg (by positivity)) (integral_nonneg fun _ => sq_nonneg _)
  have hc := mul_pos (div_pos (c_pos (d-1)) (by norm_num : (0:ℝ)<4)) (pow_pos hk (d-1))
  rw [Atlas.relative,abs_div,abs_of_pos hp,div_le_iff₀ hp,add_mul]
  change |deficit (patch A j i).spectrum (patch A j i).ψ +
    c (d-1) / 4 * (x j).k^(d-1) * Q.frame.partition.wallMass i| ≤ _
  apply (abs_add_le _ _).trans
  apply add_le_add h
  change |c (d-1) / 4 * (x j).k^(d-1) * Q.frame.partition.wallMass i| ≤ _
  rw [abs_of_nonneg (mul_nonneg hc.le he)]
  refine (mul_le_mul_of_nonneg_left (Q.wall i) hc.le).trans_eq ?_
  rw [mul_pow]
  ring

theorem large_chart (law : SingleChart d) : A.Large := by
  intro φ hφ i ht
  let F := A.comp hφ
  have hl : 20*A.σ ≤ 1 := by linarith [A.size.small,mul_nonneg A.size.pos.le A.size.smooth]
  obtain ⟨C,hC⟩ := Problem.physical law A.size.pos hl (fun j => smooth_at F j (i j)) (uniform F i) ht
  exact ⟨_,(hC.mono fun j hj => with_wall F (j := j) (i := i j) hj).frequently⟩

theorem models (h : SingleChart d) (hr : Refined d) : ModelEstimates d := by
  intro x U A T ht hk _
  exact ⟨A.rough (large_chart A h),refine_at A hr ht hk⟩

end Stacks.Short
