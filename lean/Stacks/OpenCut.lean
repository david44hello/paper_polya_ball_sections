-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PatchTrace

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Metric
namespace Stacks.Short
variable {d : ℕ} {D : Set (Euc d)} {q : ℝ} (S : Patch.Spectrum D q)

def openBand (t : ℝ) :=
  ((finite_spectrum S.dim S.domain (t^2)).toFinset).filter fun i => dirichletEig0 D i < t^2

theorem mem_openBand (t : ℝ) (i : ℕ) : i ∈ openBand S t ↔ dirichletEig0 D i < t^2 := by
  simp only [openBand,Finset.mem_filter,Set.Finite.mem_toFinset,Set.mem_ofPred_eq]
  exact and_iff_right_of_imp le_of_lt

def sumTrace (η : Euc d → ℝ) (F : Finset ℕ) :=
  ∫ x in D, η x^2 * ∑ i ∈ F, S.φ i x^2

theorem sumTrace_mono {η : Euc d → ℝ} (hc : Continuous η) (hb : ∀ x, η x^2 ≤ 1) :
    Monotone (sumTrace S η) := by
  have hi (F : Finset ℕ) : IntegrableOn (fun x => η x^2 * ∑ i ∈ F, S.φ i x^2) D := by
    have h : Integrable (fun x => ∑ i ∈ F, S.φ i x^2) :=
      integrable_finsetSum F fun i _ => (S.basis.rep i).lp.integrable_sq
    refine (h.bdd_mul (c := 1) (hc.pow 2).aestronglyMeasurable
      (.of_forall fun x => ?_)).integrableOn
    rw [Pi.pow_apply,Real.norm_of_nonneg (sq_nonneg _)]
    exact hb _
  intro F G hFG
  exact integral_mono (hi _) (hi _) fun x => mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg hFG fun i _ _ => sq_nonneg _) (sq_nonneg _)

/-- A uniform estimate with strict spectral endpoint passes to the
closed endpoint at the same cost by approaching from above. -/
theorem closed_endpoint {η : Euc d → ℝ} (hc : Continuous η) (hb : ∀ x, η x^2 ≤ 1)
    (hq : 0 < q) {K C V : ℝ} (hK : K ≤ q)
    (h : ∀ t : ℝ, K ≤ t → |sumTrace S η (openBand S t) - t^d*V| ≤ C*t^(d-1)) :
    |sumTrace S η S.active - q^d*V| ≤ C*q^(d-1) := by
  have hm := sumTrace_mono S hc hb
  have hl : openBand S q ⊆ S.active := by
    intro i hi
    exact (S.mem_active i).mpr ((mem_openBand S _ i).mp hi).le
  have hu : sumTrace S η S.active ≤ q^d*V+C*q^(d-1) := by
    have hcont : Continuous (fun t : ℝ => t^d*V+C*t^(d-1)) := by fun_prop
    apply ge_of_tendsto (hcont.continuousWithinAt (x := q) (s := Ioi q)).tendsto
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hg := mem_Ioi.mp ht
    have hsub : S.active ⊆ openBand S t := by
      intro i hi
      exact (mem_openBand S _ _).mpr (((S.mem_active i).mp hi).trans_lt (by nlinarith))
    exact (hm hsub).trans (by linarith [(abs_le.mp (h t (hK.trans hg.le))).2])
  exact abs_le.mpr ⟨by linarith [(abs_le.mp (h q hK)).1,hm hl],by linarith⟩

end Stacks.Short
