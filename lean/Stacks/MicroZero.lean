-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.MicroSource

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Packets Stacks.FreeWave Metric
open scoped ContDiff RealInnerProductSpace
namespace Stacks.Micro
variable {d : ℕ} {D E : Set (Euc d)} {k r : ℝ} (S : Patch.Spectrum D k)
variable {χ v u : Euc d → ℝ} {g : Fin d → Euc d → ℝ}

def LimitL2 (f : ℕ → Euc d → ℝ) (u : Euc d → ℝ) :=
  (∀ n, MemLp (f n) 2) ∧ MemLp u 2 ∧
    Tendsto (fun n => mass (f n - u)) atTop (𝓝 0)

def ZeroBoundary (E : Set (Euc d)) (u : Euc d → ℝ) :=
  ∃ z : ℕ → testFunctions E, LimitL2 (fun n => (z n).val) u ∧
    ∀ i, ∃ p, LimitL2 (fun n => pd i (z n).val) p

variable {f h : ℕ → Euc d → ℝ}

theorem mul_lp (hχ : χ ∈ testFunctions univ) (hu : MemLp u 2) :
    MemLp (fun x => χ x*u x) 2 := by
  obtain ⟨C,hC⟩ := hχ.2.1.exists_bound_of_continuous hχ.1.continuous
  apply (hu.const_mul C).mono (hχ.1.continuous.aestronglyMeasurable.mul hu.aestronglyMeasurable)
  exact .of_forall fun x => by
    rw [Pi.mul_apply,norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_right ((hC x).trans (le_abs_self C)) (norm_nonneg _)

theorem LimitL2.mul (hf : LimitL2 f u) (hχ : χ ∈ testFunctions univ) :
    LimitL2 (fun n x => χ x*f n x) (fun x => χ x*u x) := by
  obtain ⟨C,hC⟩ := hχ.2.1.exists_bound_of_continuous hχ.1.continuous
  refine ⟨fun n => mul_lp hχ (hf.1 n),mul_lp hχ hf.2.1,?_⟩
  have ht := hf.2.2.const_mul (C^2)
  rw [mul_zero] at ht
  refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) ?_ ht
  intro n
  unfold mass
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    (((hf.1 n).sub hf.2.1).integrable_sq.const_mul _) (.of_forall fun x => ?_)
  simp only [Pi.sub_apply,← mul_sub,mul_pow]
  have hh := pow_le_pow_left₀ (norm_nonneg _) (hC x) 2
  rw [Real.norm_eq_abs,sq_abs] at hh
  exact mul_le_mul_of_nonneg_right hh (sq_nonneg _)

theorem LimitL2.add (hf : LimitL2 f u) (hh : LimitL2 h v) :
    LimitL2 (fun n x => f n x+h n x) (fun x => u x+v x) := by
  refine ⟨fun n => (hf.1 n).add (hh.1 n),hf.2.1.add hh.2.1,?_⟩
  have ht := (hf.2.2.add hh.2.2).const_mul 2
  simp only [zero_add,mul_zero] at ht
  refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) ?_ ht
  intro n
  have hi := ((hf.1 n).sub hf.2.1).integrable_sq
  have hj := ((hh.1 n).sub hh.2.1).integrable_sq
  unfold mass
  rw [← integral_add hi hj,← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    ((hi.add hj).const_mul _) (.of_forall fun x => ?_)
  simp only [Pi.sub_apply]
  nlinarith only [sq_nonneg ((f n x-u x)-(h n x-v x))]

theorem zero_product (hχ : χ ∈ testFunctions univ)
    (hs : ∀ x ∈ tsupport χ, x ∈ D → x ∈ E)
    (z : ℕ → testFunctions D) (hu : LimitL2 (fun n => (z n).val) u)
    (hg : ∀ i, LimitL2 (fun n => pd i (z n).val) (g i)) :
    ZeroBoundary E (fun x => χ x * u x) := by
  refine ⟨fun n => ⟨_,restrict_test hχ (z n).property hs⟩,hu.mul hχ,fun i => ?_⟩
  have h₁ := hu.mul (pd_mem hχ i)
  have h₂ := (hg i).mul hχ
  refine ⟨fun x => pd i χ x*u x+χ x*g i x,?_⟩
  change LimitL2 (fun n => pd i (fun x => χ x * (z n).val x)) _
  have he n : pd i (fun x => χ x * (z n).val x) =
      fun x => pd i χ x * (z n).val x + χ x * pd i (z n).val x :=
    funext fun _ => pd_product (z n).property.1 hχ.1 _ _
  simp_rw [he]
  exact h₁.add h₂

end Stacks.Micro
