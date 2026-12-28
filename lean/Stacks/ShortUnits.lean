-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.WindowModel

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum
open scoped ContDiff
namespace Stacks.Short

variable {d : ℕ} {σ : ℝ}
namespace Problem
variable (P : Problem d σ)

def length := σ * P.r
def map (z : Euc d) := P.a + P.length • z
def domainInUnits := P.map ⁻¹' P.D
def freq := P.k * P.length
def defining (z : Euc d) := P.f (σ • z)

theorem length_pos (hs : 0 < σ) : 0 < P.length := mul_pos hs P.pos

theorem map_cont : Continuous P.map := by unfold map; fun_prop

theorem smooth_defining : ContDiff ℝ ∞ P.defining :=
  P.regular.comp (f := fun z => σ • z) (by fun_prop)

theorem in_domain (z : Euc d) : z ∈ P.domainInUnits ↔ 0 < P.defining z := by
  unfold domainInUnits map length defining
  rw [mem_preimage, mul_comm σ, ← smul_smul]
  exact P.side _

theorem cutoff_support (hs : 0 < σ) : tsupport P.cutoff ⊆ Metric.ball 0 5 := by
  intro z hz
  have hx := P.support (tsupport_comp_subset_preimage P.ψ P.map_cont hz)
  change P.map z ∈ Metric.ball P.a (5 * σ * P.r) at hx
  rw [map,Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,
    Real.norm_of_nonneg (P.length_pos hs).le,mul_assoc,mul_comm (5 : ℝ)] at hx
  rw [Metric.mem_ball,dist_zero_right]
  exact lt_of_mul_lt_mul_left hx (P.length_pos hs).le

theorem cutoff_smooth : ContDiff ℝ ∞ P.cutoff :=
  P.smooth.comp (f := fun z => P.a + (σ * P.r) • z) (by fun_prop)

theorem floor (hs : 0 < σ) (z : Euc d) (hz : ‖z‖ ≤ 6)
    (hw : z ∈ frontier P.domainInUnits) :
    σ / 4 ≤ ‖fderiv ℝ P.defining z‖ := by
  have hx := P.map_cont.frontier_preimage_subset P.D hw
  change P.a + (σ * P.r) • z ∈ frontier P.D at hx
  rw [mul_comm σ,← smul_smul] at hx
  have hc : ‖σ • z‖ ≤ 6*σ := by
    rw [norm_smul,Real.norm_of_nonneg hs.le,mul_comm 6]
    exact mul_le_mul_of_nonneg_left hz hs.le
  have h := mul_le_mul_of_nonneg_left (P.transverse _ hc hx) hs.le
  unfold defining
  rw [fderiv_comp_smul,norm_smul,Real.norm_of_nonneg hs.le]
  linarith

theorem power_bound (hs : 0 < σ) (hl : 20*σ ≤ 1)
    (n : ℕ) {C : ℝ} (h : ∀ y : Euc d, ‖y‖ ≤ 1 → ‖iteratedFDeriv ℝ n P.f y‖ ≤ C)
    (x : Euc d) (hx : ‖x‖ ≤ 6) :
    ‖iteratedFDeriv ℝ n P.defining x‖ ≤ C := by
  let A := σ • ContinuousLinearMap.id ℝ (Euc d)
  have hd := P.spectrum.dim
  have : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  have hn : ‖A‖ = σ := by
    unfold A
    rw [norm_smul,Real.norm_of_nonneg hs.le,ContinuousLinearMap.norm_id,mul_one]
  have hy : ‖A x‖ ≤ 1 := (A.le_opNorm x).trans (by rw [hn];nlinarith)
  change ‖iteratedFDeriv ℝ n (P.f ∘ A) x‖ ≤ C
  rw [A.iteratedFDeriv_comp_right P.regular _ (by simp)]
  refine ((iteratedFDeriv ℝ n P.f (A x)).norm_compContinuousLinearMap_le
    (fun _ => A)).trans ?_
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,hn]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hs.le (by linarith))).trans (h _ hy)

end Problem

end Stacks.Short
