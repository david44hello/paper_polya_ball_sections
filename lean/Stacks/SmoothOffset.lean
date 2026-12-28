-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.SmoothModels

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Packets Stacks.Edges Metric
open scoped ContDiff ENNReal
namespace Stacks.Short
variable {d : ℕ} {σ : ℝ} {P : ℕ → Problem d σ}

namespace Convergence
variable (H : Convergence P)

def offset (j : ℕ) := (H.s j)⁻¹ • ((P j).a - H.z j)
def ratio (j : ℕ) := (P j).length / H.s j

theorem recenter (j : ℕ) (x : Euc d) :
    H.z j + H.s j • (H.offset j + H.ratio j • x) = (P j).map x := by
  rw [offset,ratio,smul_add,smul_inv_smul₀ (H.pos j).ne',smul_smul,
    mul_div_cancel₀ _ (H.pos j).ne',← add_assoc,Problem.map]
  abel

theorem limit_units (hs : 0 < σ) :
    ∃ (φ : ℕ → ℕ) (y : Euc d) (b : ℝ), StrictMono φ ∧ 0 < b ∧
      Tendsto (H.offset ∘ φ) atTop (𝓝 y) ∧ Tendsto (H.ratio ∘ φ) atTop (𝓝 b) := by
  obtain ⟨δ,G,hδ,h⟩ := H.bounds
  have hh j : H.ratio j ∈ Icc (σ*δ) (σ*G) := by
    rw [ratio,Problem.length,mem_Icc,le_div_iff₀ (H.pos j),div_le_iff₀ (H.pos j),
      mul_assoc,mul_assoc]
    exact ⟨mul_le_mul_of_nonneg_left (h j).1 hs.le,mul_le_mul_of_nonneg_left (h j).2 hs.le⟩
  have he j : H.offset j ∈ closedBall 0 (σ*G) := by
    rw [mem_closedBall,dist_zero_right,offset,norm_smul,Real.norm_of_nonneg (inv_pos.mpr (H.pos j)).le,
      inv_mul_eq_div,← dist_eq_norm,dist_comm]
    exact (div_le_div_of_nonneg_right (H.near j) (H.pos j).le).trans (hh j).2
  obtain ⟨p,hp,φ,hφ,ht⟩ := ((isCompact_closedBall _ _).prod isCompact_Icc).tendsto_subseq
    (x := fun j => (H.offset j,H.ratio j)) (fun j => ⟨he j,hh j⟩)
  exact ⟨φ,p.1,p.2,hφ,(mul_pos hs hδ).trans_le hp.2.1,ht.fst_nhds,ht.snd_nhds⟩

end Convergence
end Stacks.Short
