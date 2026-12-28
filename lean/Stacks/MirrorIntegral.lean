-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.MirrorWave
public import Stacks.PlanePair
public import Stacks.WallProbe

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Stacks.FreeWave
open scoped RealInnerProductSpace ContDiff
namespace Stacks.Polytope.Body
variable {d M : ℕ} (P : Body d M) (j : Fin P.n)

theorem reflected_integral {v h : Euc d → ℝ} (hv : Integrable v)
    (hc : Continuous h) (hh : ∀ z, |h z| ≤ 1) :
    (∫ y, P.oddExtension j v y * h y) = ∫ y, v y * (h y - h (P.image j y)) := by
  have hp := P.image_volume j
  have hi := P.image_isometry j
  have h₁ : Integrable (fun z => v z * h z) :=
    hv.mul_bdd (c := 1) hc.aestronglyMeasurable (.of_forall fun z => by
      rw [Real.norm_eq_abs];exact hh _)
  have h₂ : Integrable (fun z => v z * h (P.image j z)) :=
    hv.mul_bdd (c := 1) (hc.comp hi.continuous).aestronglyMeasurable (.of_forall fun z => by
      rw [Real.norm_eq_abs];exact hh _)
  have h₃ : Integrable (fun z => v (P.image j z) * h z) :=
    (hp.integrable_comp_of_integrable hv).mul_bdd (c := 1) hc.aestronglyMeasurable
      (.of_forall fun z => by rw [Real.norm_eq_abs];exact hh _)
  have ht := hp.integral_comp hi.isClosedEmbedding.measurableEmbedding (fun z => v (P.image j z) * h z)
  simp_rw [involution] at ht
  simp_rw [oddExtension,sub_mul,mul_sub]
  rw [integral_sub h₁ h₃,integral_sub h₁ h₂,ht]

end Stacks.Polytope.Body

open Drum Real Stacks.Slabs Stacks.WallCos Stacks.Edges
open scoped ENNReal RealInnerProductSpace
namespace Stacks.Polytope.Sample.Window
variable {d M : ℕ} {P : Body (d+1) M} {k R : ℝ} {Q : Sample P k R} {i : Fin Q.net.n}
  (A : Q.Window i)


theorem image_formula (x y ξ : Euc (d+1)) :
    ⟪ξ,x - P.image A.j y⟫ / Q.radius i =
      ⟪ξ,x-y⟫ / Q.radius i + 2 * A.depth y * A.ordinate ξ := by
  rw [P.image_eq,← sub_sub,inner_sub_right,real_inner_smul_right,ordinate,A.axis,inner_neg_left,
    real_inner_comm ξ (P.normal A.j),depth]
  ring

theorem phase_pair {v : Euc (d+1) → ℝ} (hv : v ∈ testFunctions P.region) (x ξ : Euc (d+1)) :
    (FreeWave.phase x (((2*π*Q.radius i)⁻¹) • ξ) *
      FreeWave.start (P.oddExtension A.j v) (((2*π*Q.radius i)⁻¹) • ξ)).re =
    ∫ y, v y * images (Q.radius i) A.depth A.ordinate (x,y) ξ := by
  have hi := hv.1.continuous.integrable_of_hasCompactSupport (μ := volume) hv.2.1
  have hj := (P.odd_test A.j hv).1.continuous.integrable_of_hasCompactSupport (μ := volume)
    (P.odd_test A.j hv).2.1
  let h := fun y => Real.cos (2*π*⟪(2*π*Q.radius i)⁻¹ • ξ,x-y⟫)
  have hc : Continuous h := by unfold h;fun_prop
  rw [FreeWave.phase_translation _ hj,P.reflected_integral A.j hi hc
    (fun _ => Real.abs_cos_le_one _)]
  have he (y) : h y = Real.cos (⟪ξ,x-y⟫ / Q.radius i) := by
    unfold h
    rw [real_inner_smul_left]
    have hp := Q.radius_pos i
    congr 1
    field_simp
  apply integral_congr_ae
  refine .of_forall fun y => ?_
  change v y * (h y - h (P.image A.j y)) = _
  rw [he,he,A.image_formula]
  rfl

end Stacks.Polytope.Sample.Window
