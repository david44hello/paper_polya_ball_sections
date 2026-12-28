-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.MicroProduct
public import Stacks.MicroGrad

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Packets Stacks.FreeWave Metric
open scoped ContDiff RealInnerProductSpace
namespace Stacks.Micro
variable {d : ℕ} {D E : Set (Euc d)} {k r : ℝ} (S : Patch.Spectrum D k)
variable {χ v u : Euc d → ℝ} {g : Fin d → Euc d → ℝ}

/-- The support of a product lies in the overlap, with no inference
about the other parts of the two domains. -/
theorem restrict_test (hχ : χ ∈ testFunctions univ) (hv : v ∈ testFunctions D)
    (hs : ∀ x ∈ tsupport χ, x ∈ D → x ∈ E) :
    (fun x => χ x * v x) ∈ testFunctions E := by
  refine ⟨hχ.1.mul hv.1,hχ.2.1.mul_right,fun x hx => ?_⟩
  exact hs x (tsupport_mul_subset_left hx) (hv.2.2 (tsupport_mul_subset_right hx))

theorem localized_lap (n : ℕ) (hd : WeakGradient (S.φ n) g) (hg : ∀ i, MemLp (g i) 2)
    (hχ : χ ∈ testFunctions univ) (hv : v ∈ testFunctions E)
    (hs : ∀ x ∈ tsupport χ, x ∈ E → x ∈ D) :
    (∫ x, χ x * S.φ n x * lap v x) + dirichletEig0 D n * (∫ x, χ x * S.φ n x * v x) =
      ∫ x, commutator χ (S.φ n) g x * v x := by
  have hv' := extend hv
  have hu := (S.basis.rep n).lp
  have h₁ := integral_mul hu (product_test hχ (lap_mem hv'))
  have h₂ := integral_mul hu (product_test (lap_mem hχ) hv')
  have h₃ : Integrable (fun x => S.φ n x * (∑ i, pd i (fun z => pd i χ z*v z) x)) := by
    simp only [Finset.mul_sum]
    exact integrable_finsetSum _ fun i _ =>
      integral_mul hu (pd_mem (product_test (pd_mem hχ i) hv') i)
  have h₄ : Integrable (fun x => (∑ i, pd i χ x*g i x)*v x) := by
    simp only [Finset.sum_mul]
    refine integrable_finsetSum _ fun i _ => ?_
    simp_rw [mul_assoc,mul_left_comm (pd i χ _)]
    exact integral_mul (hg i) (product_test (pd_mem hχ i) hv')
  have h₅ : Integrable (fun x => S.φ n x * (χ x * lap v x) +
      2 * (S.φ n x * (∑ i, pd i (fun z => pd i χ z*v z) x))) := h₁.add (h₃.const_mul 2)
  have he := weak S n (restrict_test hχ hv hs)
  simp_rw [lap_mul hχ hv',mul_sub,mul_add,mul_left_comm (S.φ n _) (2:ℝ)] at he
  rw [integral_sub h₅ h₂,integral_add h₁ (h₃.const_mul 2),integral_const_mul,
    parts_sum hu hg hχ hv' hd] at he
  have hm (x) : commutator χ (S.φ n) g x*v x = S.φ n x*(lap χ x*v x) +
      2*((∑ i, pd i χ x*g i x)*v x) := by unfold commutator; ring
  simp_rw [hm,mul_comm (χ _) (S.φ n _),mul_assoc (S.φ n _) (χ _)]
  rw [integral_add h₂ (h₄.const_mul 2),integral_const_mul]
  linarith only [he]

theorem comm_off {x : Euc d} (hχ : ∀ᶠ z in 𝓝 x, χ z = 1) :
    commutator χ u g x = 0 := by
  have he : χ =ᶠ[𝓝 x] fun _ => 1 := hχ
  have hz i : pd i χ =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [show fderiv ℝ χ =ᶠ[𝓝 x] fderiv ℝ (fun _ : Euc d => (1:ℝ)) from he.fderiv] with z h
    simp [pd,h]
  have h₀ i : pd i (pd i χ) x = 0 := by
    rw [pd,(hz i).fderiv_eq]
    simp
  simp [commutator,lap,h₀,fun i => (hz i).eq_of_nhds]

end Stacks.Micro
