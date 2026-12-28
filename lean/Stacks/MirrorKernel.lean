-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.MirrorIntegral

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Slabs Stacks.WallCos Stacks.Edges
open scoped ENNReal RealInnerProductSpace
namespace Stacks.Polytope.Sample.Window
variable {d M : ℕ} {P : Body (d+1) M} {k R : ℝ} {Q : Sample P k R} {i : Fin Q.net.n}
  (A : Q.Window i)

variable {T : ℝ} {f : ℝ → ℝ}

theorem filtered_value {v : Euc (d+1) → ℝ} (hv : v ∈ testFunctions P.region)
    (hf : Edges.Test f T) (hr : Rapid f) (x : Euc (d+1)) :
    FreeWave.filterWave (FreeWave.start (P.oddExtension A.j v)) f (Q.radius i) x =
    ∫ y, v y * kernel (Q.radius i) A.depth A.ordinate f (x,y) := by
  let r := Q.radius i
  let B := 2*π*r
  have hp : 0 < r := Q.radius_pos i
  have hb : 0 < B := by unfold B;positivity
  let g := FreeWave.start (P.oddExtension A.j v)
  let F := fun ξ => (FreeWave.phase x ξ * g ξ).re * f (r * FreeWave.freq ξ)
  let L := fun y ξ => v y * (images r A.depth A.ordinate (x,y) ξ * f ‖ξ‖)
  have hs : Integrable (Function.uncurry L) (volume.prod volume) := by
    have hu := hv.1.continuous.integrable_of_hasCompactSupport (μ := volume) hv.2.1
    have h := hu.mul_prod (hr.radial (show 1 ≤ d+1 by omega))
    have hc : Continuous (fun p : Euc (d+1) × Euc (d+1) =>
        images r A.depth A.ordinate (x,p.1) p.2) :=
      (images_cont A.depth_cont A.ordinate_cont r).comp
        (f := fun p : Euc (d+1) × Euc (d+1) => ((x,p.1),p.2)) (by fun_prop)
    refine (h.bdd_mul (c := 2) hc.aestronglyMeasurable (.of_forall fun p => ?_)).congr
      (.of_forall fun p => mul_left_comm _ _ _)
    rw [Real.norm_eq_abs]
    exact images_bound _ _ _ _ _
  have he (ξ : Euc (d+1)) : F (B⁻¹ • ξ) = ∫ y, L y ξ := by
    have hz : r * FreeWave.freq (B⁻¹ • ξ) = ‖ξ‖ := by
      rw [FreeWave.freq,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hb).le]
      unfold B
      field_simp
    have hw : (FreeWave.phase x (B⁻¹ • ξ) * g (B⁻¹ • ξ)).re =
        ∫ y, v y * images r A.depth A.ordinate (x,y) ξ := A.phase_pair hv x ξ
    unfold F
    rw [hz,hw,← integral_mul_const]
    exact integral_congr_ae (.of_forall fun y => mul_assoc _ _ _)
  have ht := Measure.integral_comp_smul volume F B⁻¹
  rw [finrank_euclideanSpace_fin,inv_pow,inv_inv,abs_of_pos (pow_pos hb _),smul_eq_mul] at ht
  simp_rw [he] at ht
  rw [← integral_integral_swap (f := L) hs] at ht
  rw [FreeWave.filterWave,FreeWave.value_times
    (FreeWave.filtered_moments (FreeWave.start_moments (P.odd_test A.j hv)) hf hr _)]
  change (∫ ξ, F ξ) = ∫ y, v y * ((∫ ξ, images r A.depth A.ordinate (x,y) ξ * f ‖ξ‖) / B^(d+1))
  simp_rw [← mul_div_assoc,← integral_const_mul]
  rw [integral_div,eq_div_iff (pow_ne_zero _ hb.ne'),mul_comm]
  exact ht.symm

end Stacks.Polytope.Sample.Window
