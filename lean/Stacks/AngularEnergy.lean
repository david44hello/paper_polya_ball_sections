-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Stacks.PairProbe
public import Stacks.ProfileInterval
public import Stacks.AngularSignals
public import Stacks.AngularMass
@[expose] public noncomputable section
open Drum MeasureTheory Set Filter Topology Metric Real
open scoped ENNReal RealInnerProductSpace FourierTransform ComplexConjugate
namespace Stacks.Angular
open Stacks.Stationary
variable {n l m : ℕ} {R a : ℝ} {F G : ℂ → ℂ}


open Stacks.Pair

theorem transfer (hn : 1 ≤ n) {x : Euc n} {u : Euc n → ℝ} {w : ℝ → ℝ}
    (hu : Continuous u) (hw : Continuous w) (hp : ∀ t, 0 ≤ w t)
    (hi : Integrable (fun p => w ‖p‖ * u p ^ 2))
    (hf : Continuous F) (hre : ∀ r : ℝ, (F r).im = 0)
    (hm : ∀ r : ℝ, 0 < r → realMoment x l u r = r^l * (F (r^2 : ℂ)).re) :
    IntegrableOn (fun r : ℝ => r^(n+2*l-1) * (w r * ‖F ((r^2 : ℝ):ℂ)‖^2)) (Ioi 0) := by
  let C := ((σ n).real univ * (‖x‖^l)^2)
  refine ((shells hn hi).const_mul C).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hr' : 0 < r := hr
  have hh : angular (fun p => w ‖p‖ * u p ^ 2) r =
      w r * angular (fun p => u p^2) r := by
    unfold angular
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun θ => ?_)
    dsimp only
    rw [norm_smul,Real.norm_of_nonneg hr'.le,
      mem_sphere_zero_iff_norm.mp θ.property,mul_one]
  have hb := moment_bound hn x l hu r
  rw [hm r hr',mul_pow,← pow_mul, mul_comm l 2,← Complex.ofReal_pow] at hb
  have he : ‖F ((r^2 : ℝ):ℂ)‖ ^ 2 = (F ((r^2 : ℝ):ℂ)).re ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,hre]
    ring
  rw [Real.norm_of_nonneg (by have := hp r; positivity),hh,he,
    show n+2*l-1 = n-1+2*l by omega,pow_add]
  change _ ≤ C * (r^(n-1) * (w r * _))
  change _ ≤ C * _ at hb
  linarith only [mul_le_mul_of_nonneg_left hb
    (mul_nonneg (pow_nonneg hr'.le (n-1)) (hp r))]

theorem energy (hn : 1 ≤ n) (ha : 0 < a) (hr : 0 < R)
    {x c : Euc n} {δ : ℂ} {v z : Projection.H n}
    (hv : Ball.SupportedH1 (ball c R) v) (hz : Inside c R z)
    (hf : Continuous F) (hg : Continuous G)
    (h₁ : ∀ r : ℝ, (F r).im = 0) (h₂ : ∀ r : ℝ, (G r).im = 0)
    (hm : Match a c x δ l (signal v) (signal z) F G) :
    IntegrableOn (Radial.energy (n+2*l-1) F G) (Ioi 0) := by
  have hs : Inside c R v := hv.2
  have hA := transfer hn (continuous_row a c δ (hs.continuous hr))
    (w := fun r => 1+r^2) (by fun_prop) (fun _ => by positivity)
    (weighted_row ha hv hr δ) hf h₁ (fun r h => (hm r h).1)
  have hi : Integrable (fun p => 1 * (row a c δ (signal z) p / a)^2) := by
    simpa only [div_pow,one_mul] using (row_int ha hz hr δ).div_const (a^2)
  have hB := transfer hn ((continuous_row a c δ (hz.continuous hr)).div_const a)
    (w := fun _ => 1) continuous_const (fun _ => zero_le_one) hi hg h₂
    (fun r h => (hm r h).2)
  unfold Radial.energy
  simp only [mul_add]
  simp only [one_mul] at hB
  exact hA.add hB

end Stacks.Angular
