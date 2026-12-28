-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.FreeODE
public import Stacks.WeakWave

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real
open scoped RealInnerProductSpace FourierTransform ContDiff

namespace Stacks.FreeWave
variable {d : ℕ} {g : Euc d → ℂ}

theorem multiply_int (hg : Moments g) {φ : Euc d → ℝ} (hφ : Integrable φ)
    {m : Euc d → ℝ} (hc : Continuous m) (n : ℕ) (hm : ∀ ξ, |m ξ| ≤ freq ξ ^ n) :
    Integrable (fun x => φ x * value (times m g) x) := by
  have hv : Continuous (value (times m g)) :=
    Complex.continuous_re.comp (hg.times hc n hm).smooth.continuous
  exact hφ.mul_bdd (c := amplitude g n) hv.aestronglyMeasurable
    (.of_forall fun x => by rw [Real.norm_eq_abs];exact amp_bound hg _ hm x)

theorem field_deriv (hg : Moments g) {φ : Euc d → ℝ} (hφ : Integrable φ)
    {m m' : ℝ → Euc d → ℝ} (n : ℕ)
    (hc : ∀ t, Continuous (m t)) (hc' : ∀ t, Continuous (m' t))
    (h : ∀ t ξ, |m t ξ| ≤ freq ξ ^ n) (h' : ∀ t ξ, |m' t ξ| ≤ freq ξ ^ (n+1))
    (hd : ∀ x t, HasDerivAt (fun s => value (times (m s) g) x)
      (value (times (m' t) g) x) t) (t : ℝ) :
    HasDerivAt (fun s => ∫ x, φ x * value (times (m s) g) x)
      (∫ x, φ x * value (times (m' t) g) x) t := by
  have hi (s) := multiply_int hg hφ (hc s) n (h s)
  have ht (s) := multiply_int hg hφ (hc' s) (n+1) (h' s)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s x => φ x * value (times (m s) g) x)
    (F' := fun s x => φ x * value (times (m' s) g) x)
    (s := Set.univ) univ_mem (.of_forall fun s => (hi s).1) (hi t)
    (ht t).1 (.of_forall fun x s _ => ?_) (hφ.norm.mul_const (amplitude g (n+1)))
    (.of_forall fun x s _ => (hd x s).const_mul _)).2
  rw [norm_mul,Real.norm_eq_abs (value _ _)]
  exact mul_le_mul_of_nonneg_left (amp_bound hg _ (h' s) x) (norm_nonneg _)

theorem zero_velocity (g : Euc d → ℂ) (x : Euc d) : velocity g 0 x = 0 := by
  unfold velocity value
  rw [inverse]
  simp [times,sine]

theorem coefficient (hg : Moments g) {φ : Euc d → ℝ} (hφ : Integrable φ)
    {a β : ℝ}
    (h : ∀ t : ℝ, |t| < a → (∫ x, φ x * lap (wave g t) x) =
      -β^2 * (∫ x, φ x * wave g t x)) {t : ℝ} (ht : |t| < a) :
    (∫ x, φ x * wave g t x) = Real.cos (β*t) * (∫ x, φ x * wave g 0 x) := by
  have hc (t : ℝ) : Continuous (cosine (d := d) t) := by unfold cosine freq;fun_prop
  have hs (t : ℝ) : Continuous (sine (d := d) t) := by unfold sine freq;fun_prop
  have ha (t : ℝ) : Continuous (accel (d := d) t) := by unfold accel freq;fun_prop
  refine oscillator (u := fun s => ∫ x, φ x * wave g s x)
    (v := fun s => ∫ x, φ x * velocity g s x) (by simp [zero_velocity])
    (fun s _ => field_deriv hg hφ 0 hc hs cosine_bound sine_bound (wave_time hg) s)
    (fun s h₁ => ?_) ht
  rw [← h s h₁]
  simp_rw [lap,hg.wave_lap]
  exact field_deriv hg hφ 1 hs ha sine_bound accel_bound (velocity_time hg) s

end Stacks.FreeWave
