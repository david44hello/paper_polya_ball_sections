-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Stacks.PairProbe
public import Stacks.ProfileInterval
public import Stacks.AngularBridge
@[expose] public noncomputable section
open Drum MeasureTheory Set Filter Topology Metric Real
open scoped ENNReal RealInnerProductSpace FourierTransform ComplexConjugate
namespace Stacks.Angular
open Stacks.Stationary
variable {n l m : ℕ} {R a : ℝ} {F G : ℂ → ℂ}


open Stacks.Pair
variable {c : Euc n} {v : Projection.H n}

theorem square_signal (h : Inside c R v) (hr : 0 < R) :
    Integrable (fun p => ‖signal v p‖^2) := by
  refine (Projection.squareInt (fourierL2 n v)).congr ?_
  filter_upwards [h.transform hr] with p hp
  rw [hp]

theorem row_bound (a : ℝ) (c : Euc n) (δ : ℂ) (V : Euc n → ℂ) (p : Euc n) :
    ‖row a c δ V p‖^2 ≤ ‖V ((a/(2*π)) • p)‖^2 * ‖δ‖^2 := by
  rw [row, ← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  apply (norm_inner_le_norm (𝕜 := ℝ) _ _).trans
  simp [Pair.phase,Complex.norm_exp]

theorem row_int (ha : 0 < a) (h : Inside c R v) (hr : 0 < R) (δ : ℂ) :
    Integrable (fun p => (row a c δ (signal v) p)^2) := by
  have hc := continuous_row a c δ (h.continuous hr)
  have hi := ((square_signal h hr).comp_smul (by positivity : a/(2*π) ≠ 0)).mul_const (‖δ‖^2)
  refine hi.mono' (by fun_prop) (ae_of_all _ fun p => ?_)
  rw [norm_pow]
  exact row_bound _ _ _ _ _

theorem weighted_row (ha : 0 < a) (h : Ball.SupportedH1 (ball c R) v) (hr : 0 < R) (δ : ℂ) :
    Integrable (fun p => (1+‖p‖^2)*(row a c δ (signal v) p)^2) := by
  have hs : Inside c R v := h.2
  have hc := continuous_row a c δ (hs.continuous hr)
  have hi : Integrable (fun p : Euc n => ‖(2*π) • p‖^2 * ‖signal v p‖^2) := by
    refine h.1.congr ?_
    filter_upwards [hs.transform hr] with p hp
    rw [Ball.density,hp]
  have hi' := (hi.comp_smul (by positivity : a/(2*π) ≠ 0)).mul_const (‖δ‖^2 / a^2)
  have hj : Integrable (fun p => ‖p‖^2 * (row a c δ (signal v) p)^2) := by
    refine hi'.mono' (by fun_prop) (ae_of_all _ fun p => ?_)
    rw [norm_mul,Real.norm_of_nonneg (sq_nonneg ‖p‖),norm_pow,smul_smul (2*π),
      mul_div_cancel₀ _ (by positivity : 2*π ≠ 0),norm_smul,Real.norm_of_nonneg ha.le]
    refine (mul_le_mul_of_nonneg_left (row_bound _ _ _ _ _) (sq_nonneg _)).trans_eq ?_
    field_simp
  simpa only [one_mul,add_mul] using
    (show Integrable (fun p => (row a c δ (signal v) p)^2 + ‖p‖^2 * (row a c δ (signal v) p)^2)
      from (row_int ha hs hr δ).add hj)

end Stacks.Angular
