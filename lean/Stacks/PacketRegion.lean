-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PacketInside
public import Stacks.PacketZoom
public import Stacks.EdgeShiftLimit

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Edges Stacks.Patch.Spectrum Stacks.Packets Metric Stacks.Edges.Band
open scoped RealInnerProductSpace
namespace Stacks.Polytope.Sample
variable {d M : ℕ} {P : Body (d+1) M} {k R : ℝ} (Q : Sample P k R) (i : Fin Q.net.n)
open Window

def table := P.zoom (Q.net.c i) (Q.radius_pos i)

theorem table_region (x) : x ∈ (Q.table i).region ↔ Q.net.point i x ∈ P.region := by
  rw [table,P.zoom_region]
  rfl

theorem table_spectrum :
    ∃ T : Patch.Spectrum (Q.table i).region (q Q i), ∀ (f : ℝ → ℝ) x,
      T.diagonalTest 1 f x = Q.radius i ^ (d+1) *
        Q.spec.diagonalTest (Q.radius i) f (Q.net.point i x) := by
  rw [table,P.zoom_region]
  obtain ⟨T,he,hφ⟩ := Q.spec.resize_full (Q.net.c i) (Q.radius_pos i)
  refine ⟨T,fun f x => ?_⟩
  unfold diagonalTest
  rw [← tsum_mul_left]
  refine tsum_congr fun j => ?_
  simp only [root,one_mul,he,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (Q.radius_pos i).le,
    hφ,mul_pow,Real.sq_sqrt (pow_pos (Q.radius_pos i) (d+1)).le]
  rw [mul_left_comm]
  rfl

def localSpec : Patch.Spectrum (Q.table i).region (q Q i) :=
  (Q.table_spectrum i).choose

theorem table_diag (f : ℝ → ℝ) (x) :
    (Q.localSpec i).diagonalTest 1 f x = Q.radius i ^ (d+1) *
      Q.spec.diagonalTest (Q.radius i) f (Q.net.point i x) :=
  (Q.table_spectrum i).choose_spec f x

theorem table_ae {E : Euc (d+1) → Prop} (he : ∀ᵐ x, E x) :
    ∀ᵐ x, E (Q.net.point i x) := by
  rw [ae_iff] at he ⊢
  change volume ((fun x => Q.radius i • x) ⁻¹'
    ((fun z => Q.net.c i + z) ⁻¹' {z | ¬ E z})) = 0
  rw [Measure.addHaar_preimage_smul volume (Q.radius_pos i).ne',measure_preimage_add,
    he,mul_zero]

theorem table_trace {a : ℝ} {f : ℝ → ℝ} (hf : Profile f a) :
    (∫ x, Q.test i x ^ 2 * normalized (Q.localSpec i) f (q Q i) x) =
    (∫ s, edges f (q Q i) s ∂measured Q i) / (q Q i)^d := by
  have hi := LocalCount.summable_mode Q.spec (Q.radius_pos i)
    ((hf.test (q Q i)).decay (hf.edge_rapid _))
  rw [measured,Q.spec.weighted_test (Q.net.smooth i).continuous (Q.net.bound i)
    hi (hf.test _).even,← resize_integral (Q.net.c i) (Q.radius_pos i)
      (fun x => Q.net.ψ i x ^ 2 * Q.spec.diagonalTest (Q.radius i) (edges f (q Q i)) x)]
  simp only [normalized,table_diag,Nat.add_sub_cancel,← mul_div_assoc,integral_div]
  rw [← integral_const_mul]
  congr 1
  refine integral_congr_ae (.of_forall fun x => ?_)
  exact mul_left_comm _ _ _

end Stacks.Polytope.Sample
