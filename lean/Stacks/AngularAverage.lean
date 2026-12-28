-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Stacks.AngularRealization
public import Stacks.AngularSelection
public import Stacks.AngularAntipodal
@[expose] public noncomputable section
open Drum MeasureTheory Set Filter Topology Metric Real
open scoped ENNReal RealInnerProductSpace FourierTransform ComplexConjugate
namespace Stacks.Angular
open Stacks.Stationary
variable {n l j : ℕ} {R a : ℝ} {c : Euc n} {v z : Projection.H n}


def amplitude (x : Euc n) (l : ℕ) (v : Projection.H n)
    (p : Direction n × Euc n) : ℂ := (⟪x,p.1.val⟫ : ℂ)^l * v p.2

def directionPhase (a : ℝ) (c : Euc n) (p : Direction n × Euc n) :=
  phaseCoeff a c p.1.val p.2

def average (a : ℝ) (c x : Euc n) (l : ℕ) (v : Projection.H n) :=
  transform (onProduct n) (amplitude x l v) (directionPhase a c)

theorem phase_cont (a : ℝ) (c : Euc n) : Continuous (directionPhase a c) := by
  unfold directionPhase phaseCoeff
  fun_prop

theorem amp_data (hr : 0 < R) (hv : Inside c R v) (x : Euc n) (l : ℕ) :
    CompactData (onProduct n) (window c R) (amplitude x l v) :=
  (product_data hr hv).mul (p := fun p => (⟪x,p.1.val⟫:ℂ)^l) (by fun_prop)

theorem average_entire (hr : 0 < R) (hv : Inside c R v) (x : Euc n) (l : ℕ) (a : ℝ) :
    Differentiable ℂ (average a c x l v) :=
  (amp_data hr hv x l).entire (phase_cont a c)

theorem average_coefficient (hr : 0 < R) (hv : Inside c R v) (x : Euc n) (a : ℝ) (l j : ℕ) :
    iteratedDeriv j (average a c x l v) 0 = projection x l (coefficient a c v j) := by
  have h := amp_data hr hv x l
  have hi : Integrable (fun t => directionPhase a c t ^ j * amplitude x l v t)
      ((σ n).prod volume) := (h.mul ((phase_cont a c).pow j)).int
  rw [average,h.coefficient (phase_cont a c),onProduct,integral_prod _ hi]
  refine integral_congr_ae (ae_of_all _ fun θ => ?_)
  dsimp only [coefficient,directionPhase,amplitude]
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun y => mul_left_comm _ _ _)

theorem avg_int (hr : 0 < R) (hv : Inside c R v) (x : Euc n) (a : ℝ) (l : ℕ) (w : ℂ) :
    Integrable (fun p => Complex.exp (w * directionPhase a c p) * amplitude x l v p)
      (onProduct n) :=
  ((amp_data hr hv x l).mul (by have := phase_cont a c; fun_prop)).int

def innerAvg (a : ℝ) (c x : Euc n) (l : ℕ) (v : Projection.H n) (w : ℂ) (θ : Direction n) :=
  (⟪x,θ.val⟫:ℂ)^l * transform volume (fun y => v y) (phaseCoeff a c θ.val) w

theorem disintegrate (hr : 0 < R) (hv : Inside c R v) (x : Euc n) (a : ℝ) (l : ℕ) (w : ℂ) :
    Integrable (innerAvg a c x l v w) (σ n) ∧
    average a c x l v w = ∫ θ, innerAvg a c x l v w θ ∂σ n := by
  have hi := avg_int hr hv x a l w
  have he (θ : Direction n) : innerAvg a c x l v w θ =
      ∫ y, Complex.exp (w * directionPhase a c (θ,y)) * amplitude x l v (θ,y) := by
    dsimp only [innerAvg,transform,directionPhase,amplitude]
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun y => mul_left_comm _ _ _)
  refine ⟨hi.integral_prod_left.congr (ae_of_all _ fun θ => (he θ).symm),?_⟩
  rw [average,transform,onProduct,integral_prod _ hi]
  exact integral_congr_ae (ae_of_all _ fun θ => (he θ).symm)

theorem average_parity (hr : 0 < R) (hv : Inside c R v) (x : Euc n) (a : ℝ) (l : ℕ) (w : ℂ) :
    average a c x l v (-w) = (-1:ℂ)^l * average a c x l v w := by
  rw [(disintegrate hr hv x a l (-w)).2, (disintegrate hr hv x a l w).2,
    ← antipodal (innerAvg a c x l v (-w)), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun θ => ?_)
  have he : phaseCoeff a c (flip θ).val = fun y => -phaseCoeff a c θ.val y := by
    funext y
    simp [phaseCoeff,flip]
  dsimp only [innerAvg]
  rw [he,show (flip θ).val = -θ.val from rfl,inner_neg_right]
  simp only [transform,neg_mul_neg,Complex.ofReal_neg]
  rw [← neg_one_mul (⟪x,θ.val⟫ : ℂ),mul_pow,mul_assoc]

theorem average_bound (ha : 0 < a) (hr : 0 < R) (hv : Inside c R v)
    (x : Euc n) (l : ℕ) (w : ℂ) :
    ‖average a c x l v w‖ ≤
      (∫ p, ‖amplitude x l v p‖ ∂onProduct n) * Real.exp (a * R * |w.im|) := by
  have h := amp_data hr hv x l
  rw [average,transform,← integral_mul_const]
  apply norm_integral_le_of_norm_le (h.int.norm.mul_const _)
  filter_upwards [h.support] with p hp
  by_cases hi : p ∈ window c R
  · have he : |⟪p.2-c,p.1.val⟫| ≤ R := by
      have hq := abs_real_inner_le_norm (p.2-c) p.1.val
      rw [mem_sphere_zero_iff_norm.mp p.1.property,mul_one,← dist_eq_norm] at hq
      exact hq.trans (Metric.mem_closedBall.mp hi.2)
    rw [norm_mul,mul_comm,Complex.norm_exp]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [Real.exp_le_exp]
    simp only [directionPhase,phaseCoeff,Complex.mul_re,Complex.mul_im,Complex.I_re,
      Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,mul_one,add_zero]
    have hw : w.im * ⟪p.2-c,p.1.val⟫ ≤ |w.im| * R :=
      (le_abs_self (w.im * ⟪p.2-c,p.1.val⟫)).trans (by
      rw [abs_mul];exact mul_le_mul_of_nonneg_left he (abs_nonneg _))
    linarith only [mul_le_mul_of_nonneg_left hw ha.le]
  · simp [hp hi]

end Stacks.Angular
