-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.BoxLinear

@[expose] public noncomputable section

open Drum Set MeasureTheory Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace Stacks.Boxes
open Stretch Infimum
variable {d n : ℕ} {U V : Set (Euc d)} {E F : ℝ}

/-- Transport the whole trial space. This also permits pushing an outer
approximation inward by a small smooth motion. -/
theorem transfer (e : Euc d ≃ₜ Euc d) (he : ContDiff ℝ ∞ e.symm) (hs : e '' U ⊆ V)
    (h : Trial U E n)
    (htr : ∀ u ∈ testFunctions U, energy u ≤ E * mass u →
      energy (u ∘ e.symm) ≤ F * mass (u ∘ e.symm)) :
    Trial V F n := by
  obtain ⟨W,hw,hle,hf,hq⟩ := h
  let L : (Euc d → ℝ) ≃ₗ[ℝ] (Euc d → ℝ) :=
    { toFun := fun u => u ∘ e.symm, invFun := fun u => u ∘ e,
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl,
      left_inv := fun u => funext fun z => congrArg u (e.symm_apply_apply z),
      right_inv := fun u => funext fun z => congrArg u (e.apply_symm_apply z) }
  refine ⟨W.map L.toLinearMap, inferInstance, ?_, (LinearEquiv.finrank_map_eq L W).trans hf, ?_⟩
  · rintro _ ⟨u,hu,rfl⟩
    have hh := hle hu
    refine ⟨hh.1.comp he,hh.2.1.comp_homeomorph e.symm,?_⟩
    rw [e.image_eq_preimage_symm] at hs
    exact (tsupport_comp_subset_preimage u he.continuous).trans ((preimage_mono hh.2.2).trans hs)
  · rintro _ ⟨u,hu,rfl⟩
    exact htr u (hle hu) (hq u hu)

theorem mass_map (A : Stretch.Map d) (v : Euc d → ℝ) :
    mass (v ∘ A.symm) = jac A * mass v := by
  have h := move A (U := univ) MeasurableSet.univ (fun x => (v (A.symm x))^2)
  simpa [Set.image_univ,A.surjective.range_eq,mass] using h

theorem isometry_le (hd : 1 ≤ d) (hu : IsBoundedPosOpen U)
    (A : Euc d ≃ₗᵢ[ℝ] Euc d) (E : ℝ) :
    dirichletCount U E ≤ dirichletCount (A '' U) E := by
  let B := A.toContinuousLinearEquiv
  refine count_of_trials hd (good_map B hu).isFiniteVolOpen fun t ht => ?_
  refine transfer B.toHomeomorph B.symm.contDiff Subset.rfl
    (trial_of_count hd hu.1 hu.2.1 ht) ?_
  intro v hv he
  change energy (v ∘ B.symm) ≤ t * mass (v ∘ B.symm)
  rw [mass_map,mul_left_comm]
  have hb : ‖B.symm.toContinuousLinearMap‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      (fun z => by change ‖A.symm z‖ ≤ _; rw [A.symm.norm_map,one_mul])
  refine (energy_bound B hv).trans (mul_le_mul_of_nonneg_left
    (le_trans ?_ he) (jac_pos B).le)
  apply mul_le_of_le_one_left
  · exact integral_nonneg fun x => by rw [grad_formula]; positivity
  · exact pow_le_one₀ (norm_nonneg _) hb

theorem isometry (hd : 1 ≤ d) (hu : IsBoundedPosOpen U)
    (A : Euc d ≃ₗᵢ[ℝ] Euc d) (E : ℝ) :
    dirichletCount (A '' U) E = dirichletCount U E := by
  refine le_antisymm ?_ (isometry_le hd hu A E)
  have h := isometry_le hd (good_map A.toContinuousLinearEquiv hu) A.symm E
  change dirichletCount (A '' U) E ≤ dirichletCount (A.symm '' (A '' U)) E at h
  simpa [image_image] using h

end Stacks.Boxes
