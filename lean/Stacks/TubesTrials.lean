-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.PolytopeSlab
public import Drum.Proofs.Spectrum

@[expose] public section

noncomputable section
namespace Stacks.Tubes

open Drum MeasureTheory Set
open scoped ContDiff ENNReal RealInnerProductSpace

variable {d n : ℕ} {U : Set (Euc d)} {v : Fin n → Euc d → ℝ}

/-- At a point in at most one support the square of a sum is diagonal. -/
theorem square_sum (a w : Fin n → ℝ) (h : ∀ i j, i ≠ j → w i ≠ 0 → w j = 0) :
    (∑ i, a i * w i)^2 = ∑ i, a i ^ 2 * w i ^ 2 := by
  by_cases hw : ∃ i, w i ≠ 0
  · obtain ⟨i, hi⟩ := hw
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
      (fun j _ hj => by rw [h i j hj.symm hi, mul_zero]),
      Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
      (fun j _ hj => by simp [h i j hj.symm hi]), mul_pow]
  · push Not at hw
    simp [hw]

theorem disjoint_mass (hv : ∀ i, v i ∈ testFunctions U)
    (hd : Pairwise fun i j => Disjoint (tsupport (v i)) (tsupport (v j))) (a : Fin n → ℝ) :
    mass (∑ i, a i • v i) = ∑ i, a i ^ 2 * mass (v i) := by
  have he : (fun x => ((∑ i, a i • v i) x)^2) = fun x => ∑ i, a i ^ 2 * v i x ^ 2 := by
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact square_sum a (fun i => v i x) (fun i j hij hi =>
      image_eq_zero_of_notMem_tsupport fun hj =>
        Set.disjoint_left.mp (hd hij) (subset_tsupport _ hi) hj)
  unfold mass
  rw [he, integral_finsetSum _ (fun i _ =>
    (Polytope.square_integrable (hv i).1.continuous (hv i).2.1).const_mul _)]
  exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _

theorem sum_pd (hv : ∀ i, v i ∈ testFunctions U) (a : Fin n → ℝ) (l : Fin d) (x : Euc d) :
    pd l (∑ i, a i • v i) x = ∑ i, a i * pd l (v i) x := by
  have hf (i) : DifferentiableAt ℝ (v i) x := (hv i).1.differentiable (by simp) x
  unfold pd
  rw [fderiv_sum (fun i _ => (hf i).const_smul (a i))]
  change (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single l 1)) _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fderiv_const_smul (hf i), map_smul]
  rfl

theorem disjoint_energy (hv : ∀ i, v i ∈ testFunctions U)
    (hd : Pairwise fun i j => Disjoint (tsupport (v i)) (tsupport (v j))) (a : Fin n → ℝ) :
    energy (∑ i, a i • v i) = ∑ i, a i ^ 2 * energy (v i) := by
  have he : gradSq (∑ i, a i • v i) = fun x => ∑ i, a i ^ 2 * gradSq (v i) x := by
    funext x
    have hs (l : Fin d) :
        (∑ i, a i * pd l (v i) x)^2 = ∑ i, a i^2 * pd l (v i) x ^ 2 := by
      apply square_sum a (fun i => pd l (v i) x)
      intro i j hij hi
      have hz (u : Euc d → ℝ) (hu : x ∉ tsupport u) : pd l u x = 0 := by
        rw [pd, fderiv_of_notMem_tsupport ℝ hu]
        rfl
      exact hz _ (fun hj => hi (hz _ (fun hi' => Set.disjoint_left.mp (hd hij) hi' hj)))
    simp only [gradSq, sum_pd hv, hs, Finset.mul_sum]
    rw [Finset.sum_comm]
  unfold energy
  rw [he, integral_finsetSum _ (fun i _ => (Polytope.gradSq_integrable (hv i)).const_mul _)]
  exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _

theorem trial_nonneg {M : ℝ} (V : Submodule ℝ (Euc d → ℝ)) (hv : V ≤ testFunctions U)
    (hn : Module.finrank ℝ V = n+1) (he : ∀ u ∈ V, energy u ≤ M * mass u) : 0 ≤ M := by
  have hne : V ≠ ⊥ := by
    intro h
    rw [h] at hn
    simp at hn
  obtain ⟨u, hu, hu'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hm := Polytope.mass_pos (hv hu) hu'
  have hp : 0 ≤ energy u := integral_nonneg fun x =>
    Finset.sum_nonneg fun i _ => sq_nonneg _
  exact nonneg_of_mul_nonneg_left (hp.trans (he u hu)) hm

/-- The min-max principle on disjointly supported smooth test functions, with
the same Rayleigh upper bound on every linear combination. -/
theorem disjoint_trial {v : Fin (n+1) → Euc d → ℝ} (hv : ∀ i, v i ∈ testFunctions U)
    (hd : Pairwise fun i j => Disjoint (tsupport (v i)) (tsupport (v j)))
    (hn : ∀ i, v i ≠ 0) {M : ℝ} (he : ∀ i, energy (v i) ≤ M * mass (v i)) :
    dirichletEig0 U n ≤ M := by
  have hlin : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    obtain ⟨x, hx⟩ := Function.ne_iff.mp (hn i)
    change v i x ≠ 0 at hx
    have h := congrFun ha x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)] at h
    · exact (mul_eq_zero.mp h).resolve_right hx
    · intro j _ hj
      have hz : x ∉ tsupport (v j) := fun h' =>
        Set.disjoint_left.mp (hd hj.symm) (subset_tsupport _ hx) h'
      rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]
  refine csInf_le ⟨0, ?_⟩ ⟨Submodule.span ℝ (range v), ?_, ?_, ?_⟩
  · rintro _ ⟨V,hV,hN,hE⟩
    exact trial_nonneg V hV hN hE
  · exact Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact hv i)
  · rw [finrank_span_eq_card hlin, Fintype.card_fin]
  · intro u hu
    rw [Submodule.mem_span_range_iff_exists_fun] at hu
    obtain ⟨a, rfl⟩ := hu
    rw [disjoint_energy hv hd, disjoint_mass hv hd, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    exact (mul_le_mul_of_nonneg_left (he i) (sq_nonneg _)).trans_eq (mul_left_comm _ _ _)

end Stacks.Tubes
end
