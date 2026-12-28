-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Stacks.Kernel
public import Stacks.CausalOperator
public import Stacks.CausalBase
@[expose] public noncomputable section

open MeasureTheory Set Filter Topology Real
open scoped ENNReal RealInnerProductSpace FourierTransform Convolution ContDiff
namespace Stacks.Causal
open Stationary
variable {R t : ℝ} {φ η f : ℝ → ℝ}


open Stacks.Even

theorem op_test (h : Test R φ) (L : ℕ) : Test R (op L φ) := by
  induction L with
  | zero => exact h
  | succ L ih =>
    rw [op]
    simpa [Pi.sub_def] using ih.deriv_test.deriv_test.sub_mul ih 1

theorem op_conv (hf : LocallyIntegrable f) (h : Test R φ) (L : ℕ) :
    op L (convolve f φ) = convolve f (op L φ) := by
  induction L with
  | zero => rfl
  | succ L ih =>
    have hh := op_test h L
    rw [op,op,ih,deriv_convolve hh hf,deriv_convolve hh.deriv_test hf,
      convolve_sub hh.deriv_test.deriv_test hh hf]

theorem integrate_op {u v : ℝ → ℝ} (h : Test R φ) {a : ℝ}
    (hu : ∀ x, HasDerivAt u (v x) x) (hv : ∀ x, HasDerivAt v (a * u x) x) (L : ℕ) :
    action u (op L φ) = (a-1)^L * action u φ := by
  have hc : Continuous u := continuous_iff_continuousAt.mpr fun x => (hu x).continuousAt
  have hc' : Continuous v := continuous_iff_continuousAt.mpr fun x => (hv x).continuousAt
  induction L with
  | zero => simp [op]
  | succ L ih =>
    have ht := op_test h L
    have he : action u (op (L+1) φ) =
        action u (deriv (deriv (op L φ))) - action u (op L φ) := by
      simp only [action,op,Pi.sub_apply,sub_mul]
      exact integral_sub (ht.deriv_test.deriv_test.integrable hc.locallyIntegrable)
        (ht.integrable hc.locallyIntegrable)
    rw [he, action_by_parts ht.deriv_test hu hc',
      action_by_parts ht (v := fun x => a * u x) hv (continuous_const.mul hc),
      action_const_mul,ih,pow_succ]
    ring

theorem cos_op (h : Test R φ) (k : ℝ) (L : ℕ) :
    cosineTransform (op L φ) k =
      (-1:ℝ)^L * (1+k^2)^L * cosineTransform φ k := by
  have hc (x : ℝ) : HasDerivAt (cosine k) (-k * sine k x) x := by
    convert ((hasDerivAt_id' x).const_mul k).cos using 1 <;> try rfl
    simp [sine,mul_comm]
  have hs (x : ℝ) : HasDerivAt (fun x => -k * sine k x) (-(k^2) * cosine k x) x := by
    convert (sine_deriv k x).const_mul (-k) using 1
    ring
  have he (ψ) : cosineTransform ψ k = action (cosine k) ψ := by
    unfold cosineTransform action cosine
    simp_rw [mul_comm (Real.cos _)]
  rw [he,he,integrate_op h hc hs,show -(k^2)-1 = (-1:ℝ)*(1+k^2) by ring,mul_pow]

theorem exp_op (h : Test R φ) (t : ℝ) (L : ℕ) :
    action (decay t) (op L φ) =
      (-1:ℝ)^L * (1-t^2)^L * action (decay t) φ := by
  have hc (x : ℝ) : HasDerivAt (decay t) (-t * decay t x) x := by
    convert ((hasDerivAt_id' x).const_mul (-t)).exp using 1 <;> try rfl
    simp [decay,mul_comm]
  have hs (x : ℝ) : HasDerivAt (fun x => -t * decay t x) (t^2 * decay t x) x := by
    convert (hc x).const_mul (-t) using 1
    ring
  rw [integrate_op h hc hs,show t^2-1 = (-1:ℝ)*(1-t^2) by ring,mul_pow]

theorem low_op (h : Test R φ) (L : ℕ) :
    (∫ x, kernelLow ((L:ℝ)-1/2) x * φ x) =
      ∫ t in Ioo (0:ℝ) 1, (1-t^2)^L * (t * arcs t * action (decay t) φ) := by
  let G := fun t x => (1-t^2)^L * piece φ id t x
  have hi : Integrable (Function.uncurry G)
      ((volume.restrict (Ioo (0:ℝ) 1)).prod volume) := by
    have hh := piece_integrable h continuous_id (fun _ => le_rfl)
    have hc : Continuous (fun p : ℝ × ℝ => (1-p.1^2)^L) := by fun_prop
    have hb := hh.mul_bdd hc.aestronglyMeasurable (c := 1) (by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae
        (ae_restrict_mem (measurableSet_Ioo (a := (0:ℝ)) (b := 1)))] with z hz
      rw [norm_pow,Real.norm_eq_abs,abs_of_nonneg (by nlinarith [hz.1,hz.2] : 0 ≤ 1-z.1^2)]
      exact pow_le_one₀ (by nlinarith [hz.1,hz.2]) (by nlinarith [sq_nonneg z.1]))
    exact hb.congr (ae_of_all _ fun _ => mul_comm _ _)
  have hlow (x : ℝ) : kernelLow ((L:ℝ)-1/2) x * φ x =
      ∫ t in Ioo (0:ℝ) 1, G t x := by
    rw [kernelLow,← integral_mul_const]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have he : 0 < 1-t^2 := by nlinarith [ht.1,ht.2]
    rw [Real.rpow_sub he,Real.rpow_natCast,← Real.sqrt_eq_rpow]
    unfold G piece arcs
    simp only [id_eq]
    ring
  simp_rw [hlow]
  rw [← integral_integral_swap hi]
  simp only [G,piece,integral_const_mul,id_eq,action,decay,mul_comm (φ _)]

/-- Passing all powers to the test keeps the sign (-1)^L. -/
theorem pairing_op (h : Test R φ) (L : ℕ) :
    kernelPairing (-(1:ℝ)/2) (op L φ) =
      (-1:ℝ)^L * kernelPairing ((L:ℝ)-1/2) φ := by
  unfold kernelPairing
  rw [mul_add,← integral_const_mul]
  congr 1
  · refine integral_congr_ae (ae_of_all _ fun k => ?_)
    dsimp only
    rw [cos_op h,Real.rpow_sub (by positivity),Real.rpow_natCast,neg_div,
      Real.rpow_neg (by positivity)]
    ring
  · have hz := low_op (op_test h L) 0
    rw [Nat.cast_zero,zero_sub,← neg_div] at hz
    rw [hz,low_op h L,← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    dsimp only
    rw [exp_op h]
    ring

end Stacks.Causal
