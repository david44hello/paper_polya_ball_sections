-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.SmoothEcho

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Packets Stacks.FreeWave Metric
open scoped ContDiff RealInnerProductSpace FourierTransform
namespace Stacks.Micro
variable {d : ℕ} {D : Set (Euc d)} {k : ℝ} (S : Patch.Spectrum D k)
    {v : Euc d → ℝ} {w : Euc d} {A : ℝ}

theorem pd_mem (hv : v ∈ testFunctions D) (i : Fin d) :
    pd i v ∈ testFunctions D :=
  ⟨(hv.1.fderiv_right (by simp)).clm_apply contDiff_const,
    hv.2.1.fderiv_apply ℝ _, (tsupport_fderiv_apply_subset ℝ _).trans hv.2.2⟩

theorem lap_mem (hv : v ∈ testFunctions D) : lap v ∈ testFunctions D := by
  rw [show lap v = ∑ i, pd i (pd i v) by ext x; simp [lap]]
  exact (testFunctions D).sum_mem fun i _ => pd_mem (pd_mem hv i) i

def tone (a : ℝ) (w : Euc d) (b : ℝ) (x : Euc d) := Real.cos (a * ⟪w,x⟫ + b)

theorem tone_pd (a b : ℝ) (i : Fin d) (x : Euc d) :
    pd i (tone a w b) x = a * w i * tone a w (b+π/2) x := by
  have h := (((innerSL ℝ w).hasFDerivAt (x := x)).const_mul a).add_const b
  have hc := h.cos
  unfold pd
  rw [show fderiv ℝ (tone a w b) x = _ from hc.fderiv]
  simp [tone,EuclideanSpace.inner_single_right,← add_assoc,Real.cos_add_pi_div_two]
  <;> ring

theorem tone_smooth (a b : ℝ) (w : Euc d) : ContDiff ℝ ∞ (tone a w b) :=
  ((contDiff_const.mul (innerSL ℝ w).contDiff).add contDiff_const).cos

theorem pd_product {u : Euc d → ℝ} (hv : ContDiff ℝ ∞ v) (hu : ContDiff ℝ ∞ u)
    (i : Fin d) (x : Euc d) :
    pd i (fun z => u z * v z) x = pd i u x * v x + u x * pd i v x := by
  rw [pd,fderiv_fun_mul (hu.differentiable (by simp) x) (hv.differentiable (by simp) x)]
  simp [pd,add_comm,mul_comm]

theorem tone_second (hv : v ∈ testFunctions D) (a b : ℝ) (i : Fin d) (x : Euc d) :
    pd i (pd i (fun z => tone a w b z * v z)) x =
      tone a w b x * pd i (pd i v) x + 2*a*(w i * pd i v x)*tone a w (b+π/2) x -
        a^2 * w i^2 * (tone a w b x*v x) := by
  have hp : pd i (fun z => tone a w b z*v z) = fun z =>
      (a*w i)*(tone a w (b+π/2) z*v z) + tone a w b z*pd i v z := by
    ext z
    rw [pd_product hv.1 (tone_smooth _ _ _),tone_pd,mul_assoc]
  have he := (tone_smooth a (b+π/2) w).mul hv.1
  have hg := (tone_smooth a b w).mul (pd_mem hv i).1
  have hu (f g : Euc d → ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
      pd i (fun z => a*w i*f z + g z) x = a*w i*pd i f x + pd i g x := by
    have hd := ((hf.differentiable (by simp) x).hasFDerivAt.const_mul (a*w i)).add
      (hg.differentiable (by simp) x).hasFDerivAt
    exact congrArg (fun L : Euc d →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) hd.fderiv
  rw [hp,hu _ _ he hg,pd_product hv.1 (tone_smooth _ _ _),pd_product (pd_mem hv i).1
    (tone_smooth _ _ _),tone_pd,tone_pd]
  have ht : tone a w (b+π/2+π/2) x = -tone a w b x := by
    rw [tone,tone,show b+π/2+π/2=b+π by ring,← add_assoc,Real.cos_add_pi]
  rw [ht]
  ring

end Stacks.Micro
