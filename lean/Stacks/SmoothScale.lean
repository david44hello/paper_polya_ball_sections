-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.SmoothWallScale
public import Stacks.SmoothMean
public import Stacks.SmoothIncrement

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Packets Stacks.Edges Metric
open scoped ContDiff ENNReal
namespace Stacks.Short
variable {d : ℕ} {σ : ℝ} {P : ℕ → Problem d σ}

variable {D : Set (Euc d)} {k : ℝ} (S : Patch.Spectrum D k) (v : Euc d → ℝ)

def leading (D : Set (Euc d)) (v : Euc d → ℝ) :=
  Stretch.c d * ∫ x in D, v x ^ 2

def second (D : Set (Euc d)) (v : Euc d → ℝ) :=
  Stretch.c (d-1) / 4 * (unitBallVol (d-1) / 2^(d-1) *
    ∫ z in frontier D, v z ^ 2 ∂μH[((d-1 : ℕ) : ℝ)])

def scaledError (S : Patch.Spectrum D k) (v : Euc d → ℝ) :=
  (countAt S v k - leading D v * k^d + second D v * k^(d-1)) / k^(d-1)

namespace Problem
variable (p : Problem d σ)

theorem wall_units (hs : 0 < σ) :
    second p.D p.ψ = second p.domainInUnits p.cutoff * p.length^(d-1) := by
  rw [second,second,p.wall_rescale hs]
  ring

theorem test_in_units (hs : 0 < σ) : p.cutoff ∈ testFunctions univ := by
  refine ⟨p.cutoff_smooth,(isCompact_closedBall (0 : Euc d) 5).of_isClosed_subset
    (isClosed_tsupport _) ((p.cutoff_support hs).trans ball_subset_closedBall),subset_univ _⟩

theorem relative_formula (hs : 0 < σ)
    (T : Patch.Spectrum p.domainInUnits p.freq) (he : deficit T p.cutoff = deficit p.spectrum p.ψ) :
    p.error / (p.k*p.r)^(d-1) = σ^(d-1)*scaledError T p.cutoff := by
  have hp := p.positive
  have hr := p.pos
  have hq : 0 < p.freq := mul_pos hp (p.length_pos hs)
  have h : countAt T p.cutoff p.freq - leading p.domainInUnits p.cutoff * p.freq^d =
      deficit p.spectrum p.ψ := by
    rw [countAt_eq T (p.test_in_units hs) (fun x => p.bound _) hq.le,show (retune T p.freq).ρ = T.ρ from rfl,
      leading,← he,deficit]
    ring
  have hh : p.error = deficit p.spectrum p.ψ + second p.D p.ψ * p.k^(d-1) := by
    unfold error deficit second
    ring
  rw [scaledError,h,hh,p.wall_units hs,freq,mul_pow,mul_pow,length,mul_pow]
  field_simp
  <;> ring

end Problem

theorem coefficients {x : ℕ → Stretch.Test d} {U : Stretch.Domain d} (A : Stretch.Atlas x U)
    (i : ∀ j, Fin (A.P j).n) :
    ∃ C : ℝ, ∀ j, let p := patch A j (i j); |leading p.domainInUnits p.cutoff| ≤ C ∧ |second p.domainInUnits p.cutoff| ≤ C := by
  have hs := A.size.pos
  have hh := (uniform A i).test hs
  let B := Stretch.c d * volume.real (closedBall (0 : Euc d) 5)
  let G := Stretch.c (d-1) / 4 * (unitBallVol (d-1) * LocalCount.unitWall (d-1)) / A.σ^(d-1)
  refine ⟨max B G,fun j => ?_⟩
  let p := patch A j (i j)
  change |leading p.domainInUnits p.cutoff| ≤ _ ∧ |second p.domainInUnits p.cutoff| ≤ _
  constructor
  · refine le_trans ?_ (le_max_left _ _)
    rw [leading,abs_mul,abs_of_pos (Stretch.c_pos _)]
    exact mul_le_mul_of_nonneg_left (hh.vol (fun j => (patch A j (i j)).domainInUnits) j)
      (Stretch.c_pos _).le
  refine le_trans ?_ (le_max_right _ _)
  have h₂ : 0 ≤ second p.domainInUnits p.cutoff :=
    mul_nonneg (div_nonneg (Stretch.c_pos _).le (by norm_num))
      (mul_nonneg (div_nonneg ENNReal.toReal_nonneg (by positivity)) (integral_nonneg fun _ => sq_nonneg _))
  rw [abs_of_nonneg h₂]
  apply le_of_mul_le_mul_right _ (pow_pos (p.length_pos hs) (d-1))
  rw [← p.wall_units hs]
  have hwall := (A.grid j).wall (i j)
  refine (mul_le_mul_of_nonneg_left hwall (div_nonneg (Stretch.c_pos _).le
    (show (0:ℝ) ≤ 4 by norm_num))).trans_eq ?_
  change _ = G * (A.σ * (A.grid j).frame.radius (i j))^(d-1)
  unfold G
  rw [mul_pow]
  field_simp

end Stacks.Short
