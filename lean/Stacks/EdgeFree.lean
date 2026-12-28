-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.EdgePiece

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open scoped ENNReal
namespace Stacks.Edges

variable {k A : ℝ} {n : ℕ} {w v : ℝ → ℝ}

/-- Free symmetric frequency density in dimension n+1. The constant A
contains the phase factor and the weighted spatial volume. -/
def free (n : ℕ) (A s : ℝ) := ((n:ℝ)+1)/2 * A * |s|^n

theorem free_mass (n : ℕ) (hk : 0 < k) (A : ℝ) :
    (∫ s in Icc (-k) k, free n A s) = A*k^(n+1) := by
  let f := fun x : ℝ => |x|^n
  have hc : Continuous f := continuous_abs.pow _
  have hp : (∫ s in (0:ℝ)..k, f s) = k^(n+1)/((n:ℝ)+1) := by
    have he : (∫ s in (0:ℝ)..k, f s) = ∫ s in (0:ℝ)..k, s^n := by
      rw [intervalIntegral.integral_of_le hk.le,intervalIntegral.integral_of_le hk.le]
      exact setIntegral_congr_fun measurableSet_Ioc fun s hs => by simp [f,abs_of_pos hs.1]
    rw [he,integral_pow,zero_pow (by omega : n+1 ≠ 0),sub_zero]
  have hn : (∫ s in -k..0, f s) = ∫ s in (0:ℝ)..k, f s := by
    simpa only [f,abs_neg,neg_zero] using
      (intervalIntegral.integral_comp_neg (a := (0:ℝ)) (b := k) f).symm
  unfold free
  rw [integral_const_mul,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -k ≤ k)]
  change _ * (∫ s in -k..k, f s) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (-k) 0) (hc.intervalIntegrable 0 k),hn,hp]
  field_simp
  ring

theorem density_add (hw : Measurable w) (hp : ∀ x, 0 ≤ w x) (hv : ∀ x, 0 ≤ v x) :
    density w + density v = density (fun x => w x + v x) := by
  unfold density
  rw [← withDensity_add_left hw.ennreal_ofReal]
  congr 1
  exact funext fun x => (ENNReal.ofReal_add (hp x) (hv x)).symm

theorem on_interval {μ ν : Measure ℝ} {I : Set ℝ} (h : (μ+ν) I ≠ ⊤) :
    μ.real I + ν.real I = (μ+ν).real I := by
  rw [add_apply,ENNReal.add_ne_top] at h
  rw [measureReal_def,measureReal_def,measureReal_def,add_apply,ENNReal.toReal_add h.1 h.2]

theorem weighted_mass (h : Measurable w) (hp : ∀ s, 0 ≤ w s) (k : ℝ) :
    (density w).real (Icc (-k) k) = ∫ s in Icc (-k) k, w s := by
  rw [← integral_indicator_one measurableSet_Icc,density,
    integral_withDensity_eq_integral_toReal_smul h.ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top),← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  exact .of_forall fun s => by
    by_cases hs : s ∈ Icc (-k) k <;> simp [hs,ENNReal.toReal_ofReal (hp s)]

theorem free_pair (hw : Measurable w) (hp : ∀ x, 0 ≤ w x) (hv : ∀ x, 0 ≤ v x)
    (hk : 0 < k) (hs : ∀ s, w s + v s = free n A s) :
    (density w).real (Icc (-k) k) + (density v).real (Icc (-k) k) = A*k^(n+1) := by
  have hc : Continuous (free n A) := by unfold free; fun_prop
  have hn (s) : 0 ≤ free n A s := (add_nonneg (hp s) (hv s)).trans_eq (hs s)
  have he := (density_add hw hp hv).trans (congrArg density (funext hs))
  have hf : (density w + density v) (Icc (-k) k) ≠ ⊤ := by
    rw [he,density,withDensity_apply _ measurableSet_Icc]
    rw [← ofReal_integral_eq_lintegral_ofReal hc.integrableOn_Icc (.of_forall hn)]
    exact ENNReal.ofReal_ne_top
  rw [on_interval hf,he,weighted_mass hc.measurable hn,free_mass _ hk]

end Stacks.Edges
