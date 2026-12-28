-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.EdgeStrip
public import Stacks.ShortJoined

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Stacks.Edges
open scoped ENNReal

namespace Stacks.Short
variable {d : ℕ} {σ : ℝ} {P : ℕ → Problem d σ}

def Problem.data (B : Problem d σ) : PatchData d where
  D := B.D
  k := B.k
  positive := B.positive
  r := B.r
  pos := B.pos
  S := B.spectrum
  η := B.ψ
  cont := B.smooth.continuous
  bound := B.bound
  wall := unitBallVol (d-1) / 2^(d-1) * ∫ z in frontier B.D, B.ψ z ^ 2 ∂μH[((d-1 : ℕ) : ℝ)]

theorem Problem.relative (B : Problem d σ) :
    B.error / (B.k * B.r)^(d-1) = B.data.normalized := by
  have hp := B.positive
  have hr := B.pos
  simp only [error,PatchData.normalized,Interior.value,Interior.q,data,deficit,add_div]
  congr 1
  rw [mul_pow]
  field_simp

theorem Convergence.high_local (H : Convergence P) :
    Tendsto (fun j => (P j).data.q) atTop atTop := by
  obtain ⟨δ,G,hd,hh⟩ := H.bounds
  apply tendsto_atTop_mono _ (H.high.const_mul_atTop hd)
  intro j
  change δ * ((P j).k * H.s j) ≤ (P j).k * (P j).r
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hh j).1 (P j).positive.le

def LocalPropagation (d : ℕ) : Prop :=
  ∀ σ : ℝ, 0 < σ → 20 * σ ≤ 1 → ∀ P : ℕ → Problem d σ,
    Problem.Uniform P → Nonempty (Convergence P) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ PatchData.Separated (fun j => (P (φ j)).data)

theorem refined_of_propagation (h : LocalPropagation d) : Refined d := by
  intro σ hs hl P hu hm
  obtain ⟨φ,hφ,hp⟩ := h σ hs hl P hu hm
  obtain ⟨H⟩ := hm
  refine ⟨φ,hφ,?_⟩
  simp_rw [Problem.relative]
  exact PatchData.limit (H.high_local.comp hφ.tendsto_atTop) hp

theorem estimates_of_propagation (hc : SingleChart d) (h : LocalPropagation d) :
    Stretch.ModelEstimates d :=
  models hc (refined_of_propagation h)

end Stacks.Short
