-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.SharpCompare

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open scoped FourierTransform

namespace Stacks.Edges

/-- The Fourier variable here uses Mathlib's cycles rather than radians. -/
structure Band where
  K : Kernel
  R : ℝ
  pos : 0 < R
  cont : Continuous K.ρ
  even : Function.Even K.ρ
  rapid : ∀ n : ℕ, Integrable (fun t => (1+|t|)^n * K.ρ t)
  outside : ∀ t : ℝ, R < |t| → 𝓕 (fun x : ℝ => (K.ρ x : ℂ)) t = 0

namespace Band
variable (B : Band)

private theorem primitive {f : ℝ → ℝ} (hc : Continuous f) (hi : Integrable f) (t : ℝ) :
    HasDerivAt (fun s => ∫ x in Ici s, f x) (-f t) t := by
  have he : (fun s => ∫ x in Ici s, f x) =
      fun s => (∫ x in Ioi (0 : ℝ), f x) - ∫ x in (0 : ℝ)..s, f x := by
    funext s
    rw [integral_Ici_eq_integral_Ioi,← intervalIntegral.integral_Ioi_sub_Ioi'
      hi.integrableOn hi.integrableOn,sub_sub_cancel]
  rw [he]
  exact (intervalIntegral.integral_hasDerivAt_right hi.intervalIntegrable
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_sub _

theorem guard_deriv (s : ℝ) :
    HasDerivAt B.K.guard (-(s * B.K.ρ s) / B.K.mean) s :=
  (primitive (continuous_id.mul B.cont) B.K.weighted s).div_const _

theorem tail_deriv (s : ℝ) : HasDerivAt B.K.tail (-B.K.ρ s) s :=
  primitive B.cont B.K.integrable s

theorem guard_cont : Continuous B.K.guard :=
  continuous_iff_continuousAt.mpr fun s => (B.guard_deriv s).continuousAt

theorem tail_cont : Continuous B.K.tail :=
  continuous_iff_continuousAt.mpr fun s => (B.tail_deriv s).continuousAt

def mass (n : ℕ) := ∫ x, (1 + |x|)^n * B.K.ρ x

theorem mass_nonneg (n : ℕ) : 0 ≤ B.mass n :=
  integral_nonneg fun x => mul_nonneg (by positivity) (B.K.nonneg x)

theorem decay (n : ℕ) (s : ℝ) : (1+|s|)^n * B.K.moment s ≤ B.mass (n+1) := by
  have haux {x : ℝ} (hx : |s| ≤ |x|) :
      (1+|s|)^n * (|x| * B.K.ρ x) ≤ (1+|x|)^(n+1) * B.K.ρ x := by
    rw [← mul_assoc,pow_succ]
    apply mul_le_mul_of_nonneg_right _ (B.K.nonneg _)
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by gcongr) _) (by linarith)
      (abs_nonneg _) (by positivity)
  have hm (S : Set ℝ) : (∫ x in S, (1+|x|)^(n+1) * B.K.ρ x) ≤ B.mass (n+1) :=
    setIntegral_le_integral (B.rapid _) (.of_forall fun x => mul_nonneg (by positivity) (B.K.nonneg x))
  unfold Kernel.moment
  rcases le_total 0 s with hs|hs
  · rw [← integral_const_mul]
    refine le_trans ?_ (hm (Ici s))
    apply setIntegral_mono_on (B.K.weighted.const_mul _).integrableOn (B.rapid _).integrableOn
      measurableSet_Ici
    intro x hx
    have h := haux (x := x) (by rw [abs_of_nonneg hs,abs_of_nonneg (hs.trans hx)];exact hx)
    simpa only [abs_of_nonneg (hs.trans hx)] using h
  · have he : (∫ x in Ici s, x * B.K.ρ x) = ∫ x in (Ici s)ᶜ, -(x * B.K.ρ x) := by
      rw [integral_neg,setIntegral_compl measurableSet_Ici B.K.weighted,
        B.K.centered,zero_sub,neg_neg]
    rw [he,← integral_const_mul]
    refine le_trans ?_ (hm (Ici s)ᶜ)
    apply setIntegral_mono_on (f := fun x => (1+|s|)^n * -(x * B.K.ρ x))
      (B.K.weighted.neg.const_mul _).integrableOn (B.rapid _).integrableOn measurableSet_Ici.compl
    intro x hx
    have hx' := (not_le.mp (show ¬ s ≤ x from hx)).le
    have h := haux (x := x) (by rw [abs_of_nonpos hs,abs_of_nonpos (hx'.trans hs)];gcongr)
    simpa only [abs_of_nonpos (hx'.trans hs),neg_mul] using h

def major (n : ℕ) (s : ℝ) := (1+|s|)^n * B.K.guard s

theorem major_nonneg (n : ℕ) (s : ℝ) : 0 ≤ B.major n s :=
  mul_nonneg (by positivity) (B.K.guard_nonneg _)

theorem major_integrable (n : ℕ) : Integrable (B.major n) := by
  have hc : Continuous (B.major n) :=
    ((continuous_const.add continuous_abs).pow _).mul B.guard_cont
  refine (integrable_inv_one_add_sq.const_mul (B.mass (n+2+1) / B.K.mean)).mono'
    hc.aestronglyMeasurable (.of_forall fun s => ?_)
  have hg : 0 < B.K.mean := B.K.pos
  have hh : 0 ≤ B.K.moment s :=
    by simpa only [zero_mul] using (le_div_iff₀ hg).mp (B.K.guard_nonneg s)
  rw [Real.norm_of_nonneg (B.major_nonneg _ _),major,Kernel.guard,← div_eq_mul_inv,
    le_div_iff₀ (by positivity : 0 < 1+s^2),← mul_div_assoc,div_mul_eq_mul_div,
    div_le_div_iff_of_pos_right hg]
  apply le_trans _ (B.decay (n+2) s)
  rw [pow_add,mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ hh
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  nlinarith [abs_nonneg s,sq_abs s]

end Band
end Stacks.Edges
