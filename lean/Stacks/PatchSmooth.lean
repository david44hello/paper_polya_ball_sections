-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PatchTrace
public import Stacks.StretchPatches
public import Stacks.SlabsSurface

@[expose] public noncomputable section

open Drum MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Stacks.Stretch
variable {d : ℕ} {x : Test d}

theorem wall_finite (x : Test d) (hs : Smooth x.U) :
    μH[((d-1 : ℕ) : ℝ)] (frontier x.D) < ⊤ := by
  cases d with
  | zero => have := x.hd; omega
  | succ m => exact Slabs.image_surface_finite hs x.A

/-- A positive radius field in shortest-axis units, on the physical domain. -/
structure PatchGrid (x : Test d) where
  smooth : Smooth x.U
  g : Euc d → ℝ
  positive : ∀ z ∈ closure x.D, 0 < g z
  σ : ℝ
  pos : 0 < σ
  small : 5 * σ ≤ 1
  net : Patch.Net (closure x.D) (fun z => σ * (x.short * g z))
  spec : Patch.Spectrum x.D x.k

theorem make_grid (x : Test d) (hu : Smooth x.U) {g : Euc d → ℝ}
    (hg : ∀ z ∈ closure x.D, 0 < g z) {σ : ℝ} (hs : 0 < σ) (hl : 5 * σ ≤ 1) :
    ∃ F : PatchGrid x, F.g = g ∧ F.σ = σ := by
  obtain ⟨N⟩ := Patch.select x.domain.2.1.isCompact_closure
    (r := fun z => σ * (x.short * g z))
    (fun z hz => mul_pos hs (mul_pos x.short_pos (hg z hz)))
  obtain ⟨S⟩ := Patch.spectrum (by have := x.hd; omega) x.domain.isFiniteVolOpen x.k
  exact ⟨⟨hu,g,hg,σ,hs,hl,N,S⟩,rfl,rfl⟩

namespace PatchGrid

variable (F : PatchGrid x)

def partition : Partition x where
  n := F.net.n
  center := F.net.c
  scale i := F.g (F.net.c i)
  positive i := F.positive _ (F.net.mem i)
  ψ := F.net.ψ
  smooth := F.net.smooth
  support i := (F.net.support i).trans (Metric.ball_subset_ball (by
    rw [← mul_assoc]
    exact mul_le_of_le_one_left (mul_pos x.short_pos (F.positive _ (F.net.mem i))).le F.small))
  unity := F.net.unity
  ρ := F.spec.ρ
  mass := F.spec.mass
  modes i := (F.net.modes F.spec i).integrableOn
  bulk i := F.net.integrableOn i volume _ x.domain.2.1.measure_lt_top
  wall i := F.net.integrableOn i _ _ (wall_finite x F.smooth)

def radius (i : Fin F.net.n) := x.short * F.g (F.net.c i)

theorem radius_pos (i : Fin F.net.n) : 0 < F.radius i :=
  mul_pos x.short_pos (F.positive _ (F.net.mem i))

theorem disjoint : Pairwise fun i j =>
    Disjoint (Metric.ball (F.net.c i) (F.σ * F.radius i))
      (Metric.ball (F.net.c j) (F.σ * F.radius j)) := F.net.disjoint

/-- The physical discrepancy before dividing by the global wall scale. -/
def localError (i : Fin F.net.n) :=
  F.partition.trace i - c d * x.k^d * F.partition.bulkMass i +
    c (d-1) / 4 * x.k^(d-1) * F.partition.wallMass i

theorem relative (i : Fin F.net.n) :
    F.partition.term i / F.partition.cost i =
      F.localError i / (x.k * F.radius i)^(d-1) := by
  have hd : d-1+1 = d := Nat.sub_add_cancel (by have := x.hd; omega)
  have hs := x.short_pos
  have hp := x.hk
  have hv := vol_pos x.domain
  have hg := F.partition.positive i
  change (F.localError i / _) / (F.partition.scale i ^ (d-1) / (vol x.D / x.short ^ d)) =
    F.localError i / (x.k * (x.short * F.partition.scale i))^(d-1)
  rw [mul_pow, mul_pow, show x.short ^ d = x.short^(d-1) * x.short by
    rw [← pow_succ,hd]]
  field_simp

theorem decomposition : x.err = ∑ i, F.partition.term i := F.partition.sum_term

end PatchGrid

end Stacks.Stretch
