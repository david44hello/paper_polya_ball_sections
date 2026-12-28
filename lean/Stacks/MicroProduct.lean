-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.MicroCrop

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Packets Stacks.FreeWave Metric
open scoped ContDiff RealInnerProductSpace
namespace Stacks.Micro
variable {d : ℕ} {D E : Set (Euc d)} {k r : ℝ} (S : Patch.Spectrum D k)
variable {χ v u : Euc d → ℝ} {g : Fin d → Euc d → ℝ}

theorem product_test (hu : u ∈ testFunctions univ) (hv : v ∈ testFunctions univ) :
    (fun x => u x * v x) ∈ testFunctions univ :=
  ⟨hu.1.mul hv.1,hu.2.1.mul_right,subset_univ _⟩

theorem extend {s : Set (Euc d)} (hv : v ∈ testFunctions s) : v ∈ testFunctions univ :=
  ⟨hv.1,hv.2.1,subset_univ _⟩

theorem Screen.test (B : Screen d r) : B.χ ∈ testFunctions univ :=
  ⟨B.smooth,(isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) B.support,
    subset_univ _⟩

/-- The product rule in a form requiring only one integration
by parts in the term containing the derivative of the multiplier. -/
theorem lap_mul (hu : u ∈ testFunctions univ) (hv : v ∈ testFunctions univ) (x : Euc d) :
    lap (fun y => u y * v y) x =
      u x * lap v x + 2 * (∑ i, pd i (fun z => pd i u z * v z) x) - lap u x * v x := by
  simp only [lap,Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : pd i (fun z => u z * v z) =
      (fun z => pd i u z * v z) + (fun z => u z * pd i v z) :=
    funext fun y => pd_product hv.1 hu.1 _ _
  have h₁ := product_test (pd_mem hu i) hv
  have h₂ := product_test hu (pd_mem hv i)
  have ha {f h : Euc d → ℝ} (hf : f ∈ testFunctions univ) (hh : h ∈ testFunctions univ) :
      pd i (f+h) x = pd i f x + pd i h x := by
    rw [pd,fderiv_add (hf.1.differentiable (by simp) x) (hh.1.differentiable (by simp) x)]
    rfl
  rw [he,ha h₁ h₂,pd_product hv.1 (pd_mem hu i).1,pd_product (pd_mem hv i).1 hu.1]
  ring

def commutator (χ u : Euc d → ℝ) (g : Fin d → Euc d → ℝ) (x : Euc d) :=
  lap χ x * u x + 2 * ∑ i, pd i χ x * g i x

def WeakGradient (u : Euc d → ℝ) (g : Fin d → Euc d → ℝ) :=
  ∀ i, ∀ f ∈ testFunctions (univ : Set (Euc d)),
    (∫ x, u x * pd i f x) = -(∫ x, g i x * f x)

theorem integral_mul (hu : MemLp u 2) (hv : v ∈ testFunctions univ) :
    Integrable (fun x => u x * v x) := hu.integrable_mul (lp_test hv)

theorem parts_sum (hu : MemLp u 2) (hg : ∀ i, MemLp (g i) 2)
    (hχ : χ ∈ testFunctions univ) (hv : v ∈ testFunctions univ) (hd : WeakGradient u g) :
    (∫ x, u x * (∑ i, pd i (fun z => pd i χ z * v z) x)) =
      -(∫ x, (∑ i, pd i χ x * g i x) * v x) := by
  have ht (i : Fin d) := product_test (pd_mem hχ i) hv
  simp only [Finset.mul_sum,Finset.sum_mul]
  have hh i x : pd i χ x * g i x * v x = g i x * (pd i χ x * v x) := by ring
  simp_rw [hh]
  rw [integral_finsetSum _ (fun i _ => integral_mul hu (pd_mem (ht i) i)),
    integral_finsetSum _ (fun i _ => integral_mul (hg i) (ht i)),← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => hd i _ (ht i)

end Stacks.Micro
