-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.FreeLaplacian

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real
open scoped RealInnerProductSpace FourierTransform ContDiff

namespace Stacks.FreeWave
variable {d : ℕ} {g : Euc d → ℂ}

def dominate (g : Euc d → ℂ) (n : ℕ) (ξ) := freq ξ ^ n * ‖g ξ‖
def amplitude (g : Euc d → ℂ) (n : ℕ) := ∫ ξ, dominate g n ξ

theorem dominate_int (hg : Moments g) (n : ℕ) : Integrable (dominate g n) := by
  unfold dominate freq
  simp_rw [mul_pow,mul_assoc]
  exact ((hg.all n).const_mul _).const_mul _

theorem under {m : Euc d → ℝ} (n : ℕ) (hm : ∀ ξ, |m ξ| ≤ freq ξ ^ n)
    (g : Euc d → ℂ) (x ξ : Euc d) :
    ‖phase x ξ * times m g ξ‖ ≤ dominate g n ξ := by
  rw [norm_mul,phase_unit,one_mul,times,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hm ξ) (norm_nonneg _)

theorem amp_bound (hg : Moments g) {m : Euc d → ℝ} (n : ℕ)
    (hm : ∀ ξ, |m ξ| ≤ freq ξ ^ n) (x : Euc d) :
    |value (times m g) x| ≤ amplitude g n := by
  rw [value,inverse]
  exact (Complex.abs_re_le_norm _).trans
    (norm_integral_le_of_norm_le (dominate_int hg n) (.of_forall (under n hm g x)))

theorem time_deriv (hg : Moments g) {m m' : ℝ → Euc d → ℝ} (n : ℕ)
    (hc : ∀ t, Continuous (m t)) (hc' : ∀ t, Continuous (m' t))
    (h : ∀ t ξ, |m t ξ| ≤ freq ξ ^ n) (h' : ∀ t ξ, |m' t ξ| ≤ freq ξ ^ (n+1))
    (hd : ∀ t ξ, HasDerivAt (fun s => m s ξ) (m' t ξ) t) (x : Euc d) (t : ℝ) :
    HasDerivAt (fun s => value (times (m s) g) x) (value (times (m' t) g) x) t := by
  let F := fun s ξ => phase x ξ * times (m s) g ξ
  let G := fun s ξ => phase x ξ * times (m' s) g ξ
  have hi (s : ℝ) : Integrable (F s) := integrable (hg.times (hc s) n (h s)).int x
  have hj (s : ℝ) : Integrable (G s) := integrable (hg.times (hc' s) (n+1) (h' s)).int x
  have hd' (ξ) (s) : HasDerivAt (fun u => F u ξ) (G s ξ) s :=
    (((hd s ξ).ofReal_comp).mul_const (g ξ)).const_mul (phase x ξ)
  have H := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
    (x₀ := t) (s := Set.univ) univ_mem (.of_forall fun s => (hi s).1) (hi t)
    (hj t).1 (.of_forall fun ξ s _ => under _ (h' s) g x ξ)
    (dominate_int hg (n+1)) (.of_forall fun ξ s _ => hd' ξ s)).2
  simp_rw [value,inverse]
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t H

def velocity (g : Euc d → ℂ) (t : ℝ) := value (times (sine t) g)
def acceleration (g : Euc d → ℂ) (t : ℝ) := value (times (accel t) g)

theorem wave_time (hg : Moments g) (x : Euc d) (t : ℝ) :
    HasDerivAt (fun s => wave g s x) (velocity g t x) t := by
  refine time_deriv hg 0 (fun t => by unfold cosine freq;fun_prop)
    (fun t => by unfold sine freq;fun_prop) cosine_bound sine_bound (fun u ξ => ?_) _ _
  simpa only [cosine,sine,mul_one] using ((hasDerivAt_id' u).const_mul (freq ξ)).cos

theorem velocity_time (hg : Moments g) (x : Euc d) (t : ℝ) :
    HasDerivAt (fun s => velocity g s x) (acceleration g t x) t := by
  refine time_deriv hg 1 (fun t => by unfold sine freq;fun_prop)
    (fun t => by unfold accel freq;fun_prop) sine_bound accel_bound (fun u ξ => ?_) _ _
  have h := (((hasDerivAt_id' u).const_mul (freq ξ)).sin.neg).mul_const (freq ξ)
  simpa only [sine,accel,mul_one,Pi.neg_apply,neg_mul,mul_assoc,sq] using h

end Stacks.FreeWave
