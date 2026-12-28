-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Stacks.Kernel
public import Stacks.CausalMix
@[expose] public noncomputable section

open MeasureTheory Set Filter Topology Real
open scoped ENNReal RealInnerProductSpace FourierTransform Convolution ContDiff
namespace Stacks.Causal
open Stationary
variable {R t : ℝ} {φ η f : ℝ → ℝ}


def piece (φ b : ℝ → ℝ) (t x : ℝ) :=
  t * arcs t * (Real.exp (-t * b x) * φ x)

theorem piece_integrable (h : Even.Test R φ) {b : ℝ → ℝ} (hb : Continuous b)
    (hs : ∀ x, |b x| ≤ |x|) :
    Integrable (Function.uncurry (piece φ b))
      ((volume.restrict (Ioo (0:ℝ) 1)).prod volume) := by
  have hp : Integrable φ := h.1.continuous.integrable_of_hasCompactSupport h.compact
  have hm := h.1.continuous
  refine ((arcs_int.1.norm.mul_prod hp.norm).const_mul (Real.exp R)).mono' ?_ ?_
  · unfold Function.uncurry piece arcs
    fun_prop
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (ae_restrict_mem (measurableSet_Ioo (a := (0:ℝ)) (b := 1)))] with p ht
  change ‖piece φ b p.1 p.2‖ ≤ Real.exp R * (‖arcs p.1‖ * ‖φ p.2‖)
  by_cases hz : φ p.2 = 0
  · simp [piece,hz]
  have hx := abs_lt.mpr (h.2 (subset_tsupport φ hz))
  have he : -p.1 * b p.2 ≤ R := by
    calc
      _ ≤ |-p.1 * b p.2| := le_abs_self _
      _ = p.1 * |b p.2| := by rw [abs_mul, abs_neg,abs_of_pos ht.1]
      _ ≤ |b p.2| := mul_le_of_le_one_left (abs_nonneg _) ht.2.le
      _ ≤ R := (hs _).trans hx.le
  rw [piece,norm_mul,norm_mul,norm_mul,Real.norm_of_nonneg ht.1.le,Real.norm_of_nonneg
    (Real.exp_pos _).le]
  calc
    _ ≤ 1 * ‖arcs p.1‖ * (Real.exp R * ‖φ p.2‖) := by
      have := ht.2.le
      gcongr
    _ = _ := by ring

def halfKernel (b : ℝ → ℝ) (x : ℝ) := ∫ t in Ioo (0:ℝ) 1, t * arcs t * Real.exp (-t*b x)

theorem piece_int (h : Even.Test R φ) {b : ℝ → ℝ} (hb : Continuous b)
    (hs : ∀ x, |b x| ≤ |x|) :
    Integrable (fun x => halfKernel b x * φ x) ∧
    (∫ x, halfKernel b x * φ x) =
      ∫ t in Ioo (0:ℝ) 1, t * arcs t * ∫ x, Real.exp (-t * b x)*φ x := by
  have hi := piece_integrable h hb hs
  have he (x) : halfKernel b x * φ x = ∫ t in Ioo (0:ℝ) 1, piece φ b t x := by
    simp only [piece,halfKernel,← mul_assoc,integral_mul_const]
  simp_rw [he]
  refine ⟨hi.integral_prod_right,?_⟩
  rw [← integral_integral_swap hi]
  simp only [piece,integral_const_mul]

theorem kernel_low (x : ℝ) : kernelLow (-(1:ℝ)/2) x = halfKernel id x := by
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  have hp : 0 < 1-t^2 := by nlinarith [ht.1,ht.2]
  rw [neg_div,Real.rpow_neg hp.le,← Real.sqrt_eq_rpow,arcs,id_eq,one_div]

theorem halfKernel_diff (x : ℝ) :
    halfKernel id x - halfKernel abs x = π * Odd.tail (-x) := by
  by_cases hx : 0 ≤ x
  · simp [halfKernel,abs_of_nonneg hx,Odd.tail,not_lt.mpr (neg_nonpos.mpr hx)]
  have hi (a : ℝ) : IntegrableOn (fun t => t*arcs t * Real.exp (-t*a)) (Ioo 0 1) := by
    have hc : Continuous (fun t => t * Real.exp (-t*a)) := by fun_prop
    obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
      hc.continuousOn
    have hm := arcs_int.1.mul_bdd hc.aestronglyMeasurable (c := C)
      ((ae_restrict_mem measurableSet_Ioo).mono fun _ ht => hC _ (Ioo_subset_Icc_self ht))
    refine hm.congr (ae_of_all _ fun t => ?_)
    dsimp only
    ring
  have hneg := lt_of_not_ge hx
  rw [halfKernel,halfKernel,id_eq,abs_of_neg hneg,← integral_sub (hi _) (hi _),
    Odd.tail,ite_eq_left (neg_pos.mpr hneg),← mul_assoc,mul_div_cancel₀ _ Real.pi_pos.ne',
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only [arcs]
  rw [Real.sinh_eq]
  ring_nf

/-- The reflected base kernel has a unit point mass and a causal tail,
with the common factor π. -/
theorem base (h : Even.Test R φ) :
    kernelPairing (-(1:ℝ)/2) φ =
      π * (φ 0 + ∫ x, Odd.tail (-x) * φ x) := by
  obtain ⟨ha,he⟩ := piece_int h continuous_abs (fun x => (abs_abs x).le)
  have hi := (piece_int h continuous_id (fun _ => le_rfl)).1
  change high φ + _ = _
  rw [high_eq h]
  simp_rw [kernel_low]
  change π * φ 0 - (∫ t in Ioo (0:ℝ) 1, t * arcs t * ∫ x, Real.exp (-t*|x|) * φ x) + _ = _
  rw [← he,sub_add_eq_add_sub,add_sub_assoc,← integral_sub hi ha,mul_add,
    ← integral_const_mul]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [← sub_mul,halfKernel_diff,mul_assoc]

end Stacks.Causal
