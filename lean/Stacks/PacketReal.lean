-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PacketCos

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.FreeWave
open scoped RealInnerProductSpace FourierTransform ContDiff
namespace Stacks.Packets
variable {d : ℕ} {v : Euc d → ℝ} {D : Set (Euc d)}

def defect (v : Euc d → ℝ) (t : ℝ) (w x : Euc d) :=
  2 * wave (FreeWave.start v) t x - (v (x-t • w) + v (x+t • w))

theorem defect_bound (hv : v ∈ testFunctions D) (t : ℝ) (w x : Euc d) :
    defect v t w x ^ 2 ≤ 4 * ‖spread (FreeWave.start v) t w x‖^2 := by
  have he : defect v t w x = 2 * (spread (FreeWave.start v) t w x).re := by
    rw [defect,wave_eq,spread,start_inv hv]
    simp only [toC,Complex.sub_re,Complex.div_ofNat_re,Complex.add_re,Complex.ofReal_re]
    ring
  rw [he,mul_pow]
  have hh := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm
    (spread (FreeWave.start v) t w x)) 2
  rw [sq_abs] at hh
  linarith

theorem start_sq (hv : v ∈ testFunctions D) :
    Integrable (fun ξ => ‖FreeWave.start v ξ‖^2) :=
  (plancherel_core (input_int hv) (toC_memLp hv)).1

theorem defect_sq (hv : v ∈ testFunctions D) (t : ℝ) (w : Euc d) :
    Integrable (fun x => defect v t w x ^ 2) := by
  have hc := (start_moments hv).wave_smooth t
  have h := hv.1.continuous
  apply Integrable.mono' ((spread_norm (start_moments hv).int (start_sq hv) t w).1.const_mul 4)
    (by unfold defect;have hh := hc.continuous;fun_prop)
  refine .of_forall fun x => ?_
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact defect_bound hv _ _ _

def expense (v : Euc d → ℝ) (t : ℝ) (w p : Euc d) :=
  ∫ ξ, residual t w ξ ^ 2 * ‖FreeWave.start v (ξ-p)‖^2

theorem expense_int (hv : v ∈ testFunctions D) (t : ℝ) (w p : Euc d) :
    Integrable (fun ξ => residual t w ξ ^ 2 * ‖FreeWave.start v (ξ-p)‖^2) := by
  have h := (start_sq hv).comp_sub_right p
  apply h.bdd_mul (c := 4) (by unfold residual;fun_prop)
  refine .of_forall fun ξ => ?_
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact residual_bound _ _ _

theorem defect_cost (hv : v ∈ testFunctions D) (t : ℝ) (w p : Euc d) (b : ℝ) :
    (∫ x, defect (pulse v p b) t w x ^ 2) ≤ 4 * (expense v t w p + expense v t w (-p)) := by
  have hu := pulse_test hv p b
  have h := spread_norm (start_moments hu).int (start_sq hu) t w
  refine (integral_mono (defect_sq hu t w) (h.1.const_mul 4)
    (fun x => defect_bound hu t w x)).trans ?_
  rw [integral_const_mul,h.2,expense,expense,← integral_add (expense_int hv _ _ _) (expense_int hv _ _ _)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine integral_mono_of_nonneg (.of_forall fun ξ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    ((expense_int hv _ _ _).add (expense_int hv _ _ _)) (.of_forall fun ξ => ?_)
  dsimp only
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (pulse_energy hv _ _ _) (sq_nonneg _)

theorem expense_limit (hv : v ∈ testFunctions D) {R : ℕ → ℝ} {w : ℕ → Euc d}
    (hR : Tendsto R atTop atTop) (hw : ∀ j, ‖w j‖ = 1) (t : ℝ) :
    Tendsto (fun j => expense v t (w j) (R j • w j)) atTop (𝓝 0) := by
  refine (carrier_limit hR hw t (start_sq hv)).congr' (.of_forall fun j => ?_)
  dsimp only
  rw [expense,← integral_add_right_eq_self (fun ξ =>
    residual t (w j) ξ ^ 2 * ‖FreeWave.start v (ξ - R j • w j)‖^2) (R j • w j)]
  simp only [add_sub_cancel_right]

/-- For arbitrary phases and arbitrary unit directions, the real wave
at a fixed time is asymptotically the mean of two translated packets. -/
theorem real_translation (hv : v ∈ testFunctions D) {R : ℕ → ℝ} {w : ℕ → Euc d}
    (hR : Tendsto R atTop atTop) (hw : ∀ j, ‖w j‖ = 1) (t : ℝ) (b : ℕ → ℝ) :
    Tendsto (fun j => ∫ x, defect (pulse v (R j • w j) (b j)) t (w j) x ^ 2)
      atTop (𝓝 0) := by
  have hn := expense_limit hv hR (w := fun j => -w j) (fun j => by rw [norm_neg,hw]) t
  have he (j) : expense v t (-w j) (R j • -w j) = expense v t (w j) (-(R j • w j)) := by
    simp only [expense,residual,inner_neg_right,mul_neg,Real.cos_neg,smul_neg]
  simp_rw [he] at hn
  have hh := ((expense_limit hv hR hw t).add hn).const_mul 4
  rw [zero_add,mul_zero] at hh
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
    (fun j => integral_nonneg fun _ => sq_nonneg _) fun j => defect_cost hv t _ _ _

end Stacks.Packets
