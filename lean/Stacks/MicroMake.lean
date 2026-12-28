-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.MicroSeries
public import Stacks.MicroEnergy

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Packets Stacks.FreeWave Metric
open scoped ContDiff RealInnerProductSpace
namespace Stacks.Micro
variable {d : ℕ} {D E : Set (Euc d)} {k r : ℝ} (S : Patch.Spectrum D k)
variable {χ v u : Euc d → ℝ} {g : Fin d → Euc d → ℝ}

open Stacks.Short
variable {A C : ℝ} {I : Finset ℕ} {l c : ℕ → ℝ} {u₀ u₁ : ℕ → Euc d → ℝ}

theorem realize (B : Screen d r) :
    ∃ L : ℝ, 0 < L ∧
      ∀ {D E : Set (Euc d)} {k : ℝ} (S : Patch.Spectrum D k),
        (∀ x ∈ tsupport B.χ, x ∈ E ↔ x ∈ D) →
        ∀ A : ℝ, 1 ≤ A → ∀ C : ℝ, 0 ≤ C → ∀ c : ℕ → ℝ, (∑ i ∈ band S A, (c i)^2) ≤ C →
        ∃ f, Component E (r+2) A (L*C) (band S A)
          (fun i => Real.sqrt (dirichletEig0 D i)) (restricted S B.χ c) f := by
  obtain ⟨L,hL,hb⟩ := energy_cut B.test
  refine ⟨L+1,by positivity,?_⟩
  intro D E k S hs A hA C hC c hc
  obtain ⟨G,hG,hW,hE,hz⟩ := gradients_approx S
  refine ⟨generated S B.χ c G,?_,?_,?_,?_,?_⟩
  · intro i _
    obtain ⟨z,_,hv,hg⟩ := hz i
    have hv' : LimitL2 (fun n => (z n).val) (S.φ i) :=
      ⟨fun n => lp_test (z n).property,(S.basis.rep i).lp,hv⟩
    have hg' (m) : LimitL2 (fun n => pd m (z n).val) (G i m) :=
      ⟨fun n => lp_test (pd_mem (z n).property _),hG i m,hg _⟩
    exact (zero_product B.test (fun x hx => (hs x hx).mpr) z hv' hg').scale _
  · intro i _
    exact (comm_lp B.test (S.basis.rep i).lp (hG i)).const_mul _
  · intro i _ x hx
    have he : ∀ᶠ z in 𝓝 x, B.χ z = 1 :=
      (continuous_norm.continuousAt.eventually (gt_mem_nhds hx)).mono fun z h => B.one z h.le
    rw [generated,comm_off he,mul_zero]
  · intro i _ v hv
    exact restrict_equation S i (c i) (hW i) (hG i) B.test hv (fun x hx => (hs x hx).mp)
  intro a ha
  have hh : (∑ i ∈ band S A, (a i * c i)^2) ≤ C := by
    refine le_trans (Finset.sum_le_sum ?_) hc
    intro i hi
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (by
      simpa using pow_le_pow_left₀ (abs_nonneg _) (ha i hi) 2)
  constructor
  · exact (restrict_mass S B.bound _ c a).trans
      (hh.trans (le_mul_of_one_le_left hC (by linarith)))
  have hs' := hb S G hG hE A hA (fun i => a i*c i)
  simp only [generated,← mul_assoc (a _) (c _)]
  refine hs'.trans ?_
  exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ L*A^2)).trans
    (by nlinarith [mul_nonneg hC (sq_nonneg A)])

end Stacks.Micro
