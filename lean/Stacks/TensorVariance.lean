-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.TensorMarginal

@[expose] public section

open Drum MeasureTheory Set
open scoped ContDiff ENNReal

noncomputable section
namespace Stacks.Tensor

/-- Expand the nonnegative square of f - v - w + t. Separating out
(v - t)(w - t) makes the cross term vanish for independent centered tests. -/
theorem residual_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {f v w : X → ℝ} (t : ℝ)
    (hf : Integrable f μ)
    (hf2 : Integrable (fun x => f x ^ 2) μ)
    (hv2 : Integrable (fun x => v x ^ 2) μ)
    (hw2 : Integrable (fun x => w x ^ 2) μ)
    (hfv : Integrable (fun x => f x * v x) μ)
    (hfw : Integrable (fun x => f x * w x) μ)
    (hvw : Integrable (fun x => (v x - t) * (w x - t)) μ) :
    2 * ((∫ x, f x * v x ∂μ) + ∫ x, f x * w x ∂μ) + t ^ 2 ≤
      (∫ x, f x ^ 2 ∂μ) + ((∫ x, v x ^ 2 ∂μ) + ∫ x, w x ^ 2 ∂μ) +
      2 * ((∫ x, (v x - t) * (w x - t) ∂μ) + t * ∫ x, f x ∂μ) := by
  have h1 := hfv.fun_add hfw
  have h2 := hv2.fun_add hw2
  have h3 := hvw.fun_add (hf.const_mul t)
  have h4 := hf2.fun_add h2
  have h := integral_mono ((h1.const_mul 2).fun_add (integrable_const (t ^ 2)))
    (h4.fun_add (h3.const_mul 2)) (by
      intro x
      dsimp
      linarith [sq_nonneg (f x - v x - w x + t)])
  rw [integral_add (h1.const_mul 2) (integrable_const _),
    integral_add h4 (h3.const_mul 2), integral_add hf2 h2, integral_add hv2 hw2,
    integral_const_mul, integral_const_mul, integral_add hfv hfw,
    integral_add hvw (hf.const_mul t), integral_const_mul] at h
  simpa using h

namespace Split

variable {U A B : Domain} (c : Split U A B) {u : Euc U.dim → ℝ}

theorem compact_pull (hu : u ∈ testFunctions U.carrier) :
    HasCompactSupport (fun p => u (c.coords.symm p)) := by
  have hk : IsCompact (c.coords '' tsupport u) := IsCompact.image hu.2.1 c.coords.continuous
  refine hk.of_isClosed_subset (isClosed_tsupport _) (closure_minimal ?_ hk.isClosed)
  intro p hp
  exact ⟨c.coords.symm p, subset_tsupport u hp, c.coords.apply_symm_apply p⟩

theorem integral_marginal (hu : u ∈ testFunctions U.carrier) :
    (∫ x, c.marginal u x ∂prob A) = ∫ z, u z ∂prob U := by
  rw [← c.integral_symm u]
  have hc := hu.1.continuous.comp c.coords.symm.continuous
  exact (integral_prod _ (hc.integrable_of_hasCompactSupport (c.compact_pull hu))).symm

/-- Bound against arbitrary single-block tests. The square norm of each
marginal and the sharper joint inequality will follow by choosing the tests. -/
theorem marginal_bound (hu : u ∈ testFunctions U.carrier)
    {v : Euc A.dim → ℝ} (hv : v ∈ testFunctions A.carrier)
    {w : Euc B.dim → ℝ} (hw : w ∈ testFunctions B.carrier) (t : ℝ) :
    2 * ((∫ x, c.marginal u x * v x ∂prob A) + ∫ y, c.flip.marginal u y * w y ∂prob B) +
      t ^ 2 ≤ square U u + (square A v + square B w) +
        2 * (((∫ x, v x ∂prob A) - t) * ((∫ y, w y ∂prob B) - t) + t * ∫ z, u z ∂prob U) := by
  let f := fun p => u (c.coords.symm p)
  let μ := (prob A).prod (prob B)
  have hf : Continuous f := hu.1.continuous.comp c.coords.symm.continuous
  have hfc : HasCompactSupport f := c.compact_pull hu
  have hf1 : Integrable f μ := hf.integrable_of_hasCompactSupport hfc
  have hf2 : Integrable (fun p => f p ^ 2) μ :=
    (show Continuous (fun p => f p ^ 2) from hf.pow 2).integrable_of_hasCompactSupport
      (hfc.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num))
  have hfv : Integrable (fun p => f p * v p.1) μ :=
    (hf.mul (hv.1.continuous.comp continuous_fst)).integrable_of_hasCompactSupport
      (hfc.mul_right (f' := v ∘ Prod.fst))
  have hfw : Integrable (fun p => f p * w p.2) μ :=
    (hf.mul (hw.1.continuous.comp continuous_snd)).integrable_of_hasCompactSupport
      (hfc.mul_right (f' := w ∘ Prod.snd))
  have hv1 := int_test hv (prob A)
  have hw1 := int_test hw (prob B)
  have h := residual_bound (v := fun p => v p.1) (w := fun p => w p.2) t hf1 hf2
    ((int_sq_test hv (prob A)).comp_fst (prob B))
    ((int_sq_test hw (prob B)).comp_snd (prob A)) hfv hfw
    ((hv1.sub' (integrable_const t)).mul_prod (hw1.sub' (integrable_const t)))
  have e1 : (∫ p, f p * v p.1 ∂μ) = ∫ x, c.marginal u x * v x ∂prob A := by
    rw [integral_prod _ hfv]
    simp only [integral_mul_const, f, marginal]
  have e2 : (∫ p, f p * w p.2 ∂μ) = ∫ y, c.flip.marginal u y * w y ∂prob B := by
    rw [integral_prod_symm _ hfw]
    simp only [integral_mul_const, f, marginal, flip_symm, Prod.swap_prod_mk]
  have e3 : (∫ p, f p ^ 2 ∂μ) = square U u := c.integral_symm (fun z => u z ^ 2)
  have e4 : (∫ p, f p ∂μ) = ∫ z, u z ∂prob U := c.integral_symm u
  rw [e1, e2, e3, e4] at h
  unfold μ at h
  rw [integral_fun_fst (fun x => v x ^ 2), integral_fun_snd (fun y => w y ^ 2),
    integral_prod_mul (fun x => v x - t) (fun y => w y - t),
    integral_sub hv1 (integrable_const t), integral_sub hw1 (integrable_const t)] at h
  simpa only [probReal_univ, one_smul, integral_const, square] using h

theorem square_marginal_le (hu : u ∈ testFunctions U.carrier) :
    square A (c.marginal u) ≤ square U u := by
  have h := c.marginal_bound hu (c.marginal_test hu) (testFunctions B.carrier).zero_mem 0
  simp [square, ← sq] at h
  unfold square
  linarith

theorem square_marginals (hu : u ∈ testFunctions U.carrier)
    (hm : (∫ z, u z ∂prob U) = 1) :
    square A (c.marginal u) + square B (c.flip.marginal u) ≤ square U u + 1 := by
  have h := c.marginal_bound hu (c.marginal_test hu) (c.flip.marginal_test hu) 1
  rw [c.integral_marginal hu, c.flip.integral_marginal hu, hm] at h
  simp only [← sq, square] at h ⊢
  linarith

end Split

end Stacks.Tensor
end
