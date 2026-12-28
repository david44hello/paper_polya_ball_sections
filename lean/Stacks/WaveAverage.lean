-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.WaveTest
public import Stacks.FreeCoefficient

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real
open scoped RealInnerProductSpace FourierTransform ContDiff

namespace Stacks.FreeWave
variable {d : ℕ} {g : Euc d → ℂ}

variable {R : ℝ} {f : ℝ → ℝ}

def filterWave (g : Euc d → ℂ) (f : ℝ → ℝ) (r : ℝ) :=
  value (times (fun ξ => f (r * freq ξ)) g)

theorem filtered_moments (hg : Moments g) (hf : Edges.Test f R) (hr : Edges.Rapid f) (r : ℝ) :
    Moments (times (fun ξ => f (r * freq ξ)) g) := by
  obtain ⟨C,hC⟩ := hf.decay hr 0
  let m := fun ξ : Euc d => f (r * freq ξ)
  have hc : Continuous m := by have := hf.cont;unfold m freq;fun_prop
  refine ⟨(Complex.continuous_ofReal.comp hc).mul hg.cont,fun n => ?_⟩
  have hi : Integrable (fun ξ => |m ξ| * (‖ξ‖^n * ‖g ξ‖)) := by
    apply (hg.all n).bdd_mul (c := C) hc.abs.aestronglyMeasurable
    exact .of_forall fun ξ => by simpa [Real.norm_eq_abs,m] using hC (r * freq ξ)
  exact hi.congr (.of_forall fun ξ => by
    simp only [times,norm_mul,Complex.norm_real,Real.norm_eq_abs,m]
    ring)

theorem value_times {m : Euc d → ℝ} (hm : Moments (times m g)) (x : Euc d) :
    value (times m g) x = ∫ ξ, (phase x ξ * g ξ).re * m ξ := by
  rw [value,inverse,← show (∫ ξ, (phase x ξ * times m g ξ).re) =
    (∫ ξ, phase x ξ * times m g ξ).re from integral_re (integrable hm.int _)]
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  simp only [times,Complex.mul_re,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re]
  ring

theorem time_mean (hg : Moments g) (hf : Edges.Test f R) (hr : Edges.Rapid f)
    (r : ℝ) (x : Euc d) :
    filterWave g f r x = ∫ t, weight f t * wave g (2*π*r*t) x := by
  let G := fun ξ => (phase x ξ * g ξ).re
  let L := fun (t : ℝ) ξ => weight f t * (G ξ * cosine (2*π*r*t) ξ)
  have hG : Integrable G := (integrable hg.int x).re
  have hi : Integrable (Function.uncurry L) (volume.prod volume) := by
    have h := (time_data hf hr).2.1.mul_prod hG
    have hc : Continuous (fun p : ℝ × Euc d => cosine (2*π*r*p.1) p.2) := by
      unfold cosine freq
      fun_prop
    refine (h.mul_bdd (c := 1) hc.aestronglyMeasurable
      (.of_forall fun p => ?_)).congr (.of_forall fun p => mul_assoc _ _ _)
    rw [Real.norm_eq_abs]
    exact abs_cos_le_one _
  have hw (s) : wave g s x = ∫ ξ, G ξ * cosine s ξ :=
    value_times (hg.times (by unfold cosine freq;fun_prop) 0 (cosine_bound s)) _
  simp_rw [hw,← integral_const_mul]
  rw [filterWave,value_times (filtered_moments hg hf hr r),integral_integral_swap (f := L) hi]
  apply integral_congr_ae
  refine .of_forall fun ξ => ?_
  have he (t : ℝ) : L t ξ = G ξ * (weight f t * Real.cos (2*π*t*(r*freq ξ))) := by
    unfold L cosine
    rw [mul_left_comm (weight f t)]
    ring_nf
  change G ξ * f (r * freq ξ) = ∫ t, L t ξ
  simp_rw [he,integral_const_mul,reconstruct hf hr]

end Stacks.FreeWave
