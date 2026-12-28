-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.WindowBounds

@[expose] public noncomputable section

open Drum Set Filter Topology
open scoped ContDiff

namespace Stacks.Stretch
variable {d : ℕ} {x : Test d} {L G C σ : ℝ}

theorem derivative_scale {f : Euc d → ℝ} (hf : ContDiff ℝ ∞ f)
    (a : Euc d) (T : Bounded.Op d) (hT : ‖T‖ = 1) {g : ℝ} (hg : 0 < g) (z : Euc d) (n : ℕ) :
    ‖iteratedFDeriv ℝ (n+2) (fun u => (g^2)⁻¹ * f (a + T (g • u))) z‖ ≤
      ‖iteratedFDeriv ℝ (n+2) f (a + T (g • z))‖ * g^n := by
  let B := g • T
  let F := fun u => f (a + u)
  have hs : ContDiff ℝ ∞ F := hf.comp (contDiff_const.add contDiff_id)
  have hb : ‖B‖ = g := by rw [show B = g • T from rfl,norm_smul,hT,mul_one,
    Real.norm_of_nonneg hg.le]
  have he : (fun u => (g^2)⁻¹ * f (a + T (g • u))) = (g^2)⁻¹ • (F ∘ B) := by
    funext u
    rw [map_smul]
    rfl
  have hd : ContDiffAt ℝ (n+2 : ℕ) (F ∘ B) z :=
    ((hs.comp B.contDiff).of_le (by simp)).contDiffAt
  rw [he,iteratedFDeriv_const_smul_apply hd,norm_smul,
    Real.norm_of_nonneg (inv_pos.mpr (sq_pos_of_pos hg)).le,
    B.iteratedFDeriv_comp_right hs _ (by simp)]
  refine (mul_le_mul_of_nonneg_left ((iteratedFDeriv ℝ (n+2) F (B z)).norm_compContinuousLinearMap_le
    (fun _ => B)) (by positivity)).trans_eq ?_
  unfold F
  rw [iteratedFDeriv_comp_add_left,Finset.prod_const,Finset.card_univ,Fintype.card_fin,hb,
    show B z = T (g • z) by rw [map_smul];rfl,pow_add]
  field_simp

namespace Grid
variable (Q : Grid x L G C σ)

def scaled (i : Fin Q.frame.net.n) (z : Euc d) :=
  let g := Q.frame.partition.scale i
  (g^2)⁻¹ * Q.data.f (x.A.symm (Q.frame.net.c i) + x.reverseMap (g • z))

theorem scaled_eq (i : Fin Q.frame.net.n) :
    Q.scaled i = fun z => (Q.frame.radius i ^ 2)⁻¹ *
      x.pull Q.data.f (Q.frame.net.c i + Q.frame.radius i • z) := by
  funext z
  let g := Q.frame.partition.scale i
  have hs := x.short_pos
  have h : Q.frame.radius i = x.short * g := rfl
  have he : x.reverseMap (g • z) = (x.short * g) • x.A.symm z := by
    rw [show x.reverseMap (g • z) = x.short • x.A.symm (g • z) from rfl,map_smul,smul_smul]
  change (g^2)⁻¹ * Q.data.f (x.A.symm (Q.frame.net.c i) + x.reverseMap (g • z)) = _
  rw [he,h,Test.pull,map_add,map_smul,mul_pow,mul_inv]
  field_simp

theorem scaled_smooth (i : Fin Q.frame.net.n) : ContDiff ℝ ∞ (Q.scaled i) := by
  rw [scaled_eq]
  have hf := (x.pull_defines Q.data.collar.defines).1
  fun_prop

theorem derivative (i : Fin Q.frame.net.n) (z : Euc d) :
    ‖fderiv ℝ (Q.scaled i) z‖ =
      ‖fderiv ℝ (x.pull Q.data.f) (Q.frame.net.c i + Q.frame.radius i • z)‖ /
        Q.frame.radius i := by
  let r := Q.frame.radius i
  let a := Q.frame.net.c i
  let f := x.pull Q.data.f
  have hp : 0 < r := Q.frame.radius_pos i
  have hf : Differentiable ℝ f := (x.pull_defines Q.data.collar.defines).1.differentiable (by simp)
  have he : Q.scaled i = fun u => (r^2)⁻¹ * (fun v => f (a+v)) (r • u) := Q.scaled_eq i
  have ht : DifferentiableAt ℝ (fun u => (fun v => f (a+v)) (r • u)) z := by fun_prop
  rw [he, fderiv_const_mul ht, fderiv_comp_smul (f := fun v => f (a+v)) r,fderiv_comp_add_left,norm_smul,norm_smul,
    Real.norm_of_nonneg hp.le,Real.norm_of_nonneg (inv_pos.mpr (sq_pos_of_pos hp)).le]
  change _ = ‖fderiv ℝ f (a + r • z)‖ / r
  field_simp

theorem normalized (i : Fin Q.frame.net.n) :
    Q.scaled i 0 + ‖fderiv ℝ (Q.scaled i) 0‖ ^ 2 = 1 := by
  have hp := Q.frame.radius_pos i
  have hs := gauge_sq (x.pull_defines Q.data.collar.defines) (Q.frame.net.mem i)
  rw [← Q.radius_eq] at hs
  rw [Q.derivative,Q.scaled_eq]
  dsimp only
  rw [smul_zero,add_zero,div_pow,inv_mul_eq_div,
    ← add_div,← hs,div_self (sq_pos_of_pos hp).ne']

end Grid
end Stacks.Stretch
