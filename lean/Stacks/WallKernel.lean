-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.WallPush
public import Stacks.ProbeKernel

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Slabs Stacks.WallCos Stacks.Edges
open scoped ENNReal RealInnerProductSpace
namespace Stacks.Polytope.Sample.Window
variable {d M : ℕ} {P : Body (d+1) M} {k R : ℝ} {Q : Sample P k R} {i : Fin Q.net.n}
  (A : Q.Window i)

theorem oscillation (ξ : Euc (d+1)) :
    (∫ z in P.region, Q.net.ψ i z^2 *
      images (Q.radius i) A.depth A.ordinate (z,z) ξ) =
      (2 * π * Q.radius i)^(d+1) * weight A.F A.V A.W ξ := by
  let u := height A.F ξ
  let c := fun t : ℝ => Real.cos (2 * t * u)
  have hc : Continuous c := by unfold c;fun_prop
  have he (z : Euc (d+1)) : Q.net.ψ i z^2 * images (Q.radius i) A.depth A.ordinate (z,z) ξ =
      Q.net.ψ i z^2 - Q.net.ψ i z^2 * c (A.depth z) := by
    simp [images,c,u,ordinate,mul_sub]
  have h₁ := Q.net.integrableOn i volume P.region P.bounded.measure_lt_top
  have h₂ : IntegrableOn (fun z => Q.net.ψ i z^2 * c (A.depth z)) P.region :=
    h₁.mul_bdd ((hc.comp A.depth_cont).aestronglyMeasurable) (c := 1) (.of_forall
      fun x => by rw [Real.norm_eq_abs];exact Real.abs_cos_le_one _)
  simp_rw [he]
  have eq : (∫ z in P.region, Q.net.ψ i z ^ 2 * c (A.depth z)) =
      Q.radius i ^ (d+1) * transform A.W (height A.F ξ) := A.profile_integral hc
  rw [integral_sub h₁ h₂,A.bulk,eq,weight,V,mul_pow (2*π)]
  field_simp

set_option maxHeartbeats 600000 in
theorem kernel_integral {f : ℝ → ℝ} (hr : Rapid f) :
    (∫ z in P.region, Q.net.ψ i z^2 * kernel (Q.radius i) A.depth A.ordinate f (z,z)) =
      ∫ ξ, weight A.F A.V A.W ξ * f ‖ξ‖ := by
  let L := fun z ξ => Q.net.ψ i z^2 * (images (Q.radius i) A.depth A.ordinate (z,z) ξ * f ‖ξ‖)
  have hi : Integrable (Function.uncurry L)
      ((volume.restrict P.region).prod volume) := by
    have h₁ := Q.net.integrableOn i volume P.region P.bounded.measure_lt_top
    have h₂ := h₁.mul_prod (hr.radial (show 1 ≤ d+1 by omega))
    have hc : Continuous (fun p : Euc (d+1) × Euc (d+1) =>
        images (Q.radius i) A.depth A.ordinate (p.1,p.1) p.2) :=
      (images_cont A.depth_cont A.ordinate_cont (Q.radius i)).comp
        (f := fun p : Euc (d+1) × Euc (d+1) => ((p.1,p.1),p.2)) (by fun_prop)
    refine (h₂.bdd_mul (c := 2) hc.aestronglyMeasurable (.of_forall fun p => ?_)).congr
      (.of_forall fun p => mul_left_comm _ _ _)
    rw [Real.norm_eq_abs]
    exact images_bound _ _ _ _ _
  unfold kernel
  simp_rw [← mul_div_assoc,← integral_const_mul]
  rw [integral_div, integral_integral_swap (f := L) hi,← integral_div]
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  have hp := Q.radius_pos i
  change (∫ z in P.region, L z ξ) / _ = _
  unfold L
  simp_rw [← mul_assoc (Q.net.ψ i _ ^ 2)]
  rw [integral_mul_const,A.oscillation]
  field_simp

end Stacks.Polytope.Sample.Window
