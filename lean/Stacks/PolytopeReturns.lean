-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.PolytopeGeometry

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Drum
open scoped Pointwise RealInnerProductSpace

namespace Stacks.Polytope

/-! ### Directions of phase returns after unfolding a finite itinerary -/

variable {d : ℕ}

abbrev Direction (d : ℕ) := Metric.sphere (0 : Euc d) 1

/-- The surface measure of the directions in a proper subspace vanishes. -/
theorem directions_null (V : Submodule ℝ (Euc d)) (hV : V ≠ ⊤) :
    (volume : Measure (Euc d)).toSphere {ω : Direction d | ω.val ∈ V} = 0 := by
  have hs : MeasurableSet {ω : Direction d | ω.val ∈ V} :=
    (V.isClosed_of_finiteDimensional.preimage continuous_subtypeVal).measurableSet
  rw [Measure.toSphere_apply' volume hs]
  have hsub : Ioo (0 : ℝ) 1 • Subtype.val '' {ω : Direction d | ω.val ∈ V} ⊆
      (V : Set (Euc d)) := by
    rintro _ ⟨t,_,_,⟨ω,hω,rfl⟩,rfl⟩
    exact V.smul_mem t hω
  rw [measure_mono_null hsub (Measure.addHaar_submodule volume V hV),mul_zero]

/-- A return in the unfolded coordinates must fix velocity and agree with
the straight flight at some strictly positive time. -/
def returns (Q : Euc d →ₗ[ℝ] Euc d) (a : Euc d) : Set (Direction d) :=
  {ω | Q ω.val = ω.val ∧ ∃ (x : Euc d) (t : ℝ), 0 < t ∧ x + t • ω.val = Q x + a}

/-- The fixed subspace handles a nontrivial linear part. In the translation
case the velocity is parallel to the translation, which has to be nonzero. -/
theorem returns_null (hd : 2 ≤ d) (Q : Euc d →ₗ[ℝ] Euc d) (a : Euc d) :
    (volume : Measure (Euc d)).toSphere (returns Q a) = 0 := by
  by_cases h : Q = LinearMap.id
  · subst Q
    by_cases ha : a = 0
    · suffices returns (LinearMap.id) a = ∅ by rw [this,measure_empty]
      apply Set.eq_empty_of_forall_notMem
      rintro ω ⟨_,x,t,ht,he⟩
      have hz : ω.val = 0 := by
        have he' : t • ω.val = a := add_left_cancel he
        rw [← inv_smul_smul₀ ht.ne' ω.val,he',ha,smul_zero]
      have hs := ω.property
      simp [hz] at hs
    have hproper : (ℝ ∙ a) ≠ ⊤ := by
      intro he
      have hf := finrank_span_singleton (K := ℝ) ha
      rw [he,finrank_top,finrank_euclideanSpace_fin] at hf
      omega
    refine measure_mono_null ?_ (directions_null _ hproper)
    rintro ω ⟨_,x,t,ht,he⟩
    have he' : t • ω.val = a := add_left_cancel he
    exact Submodule.mem_span_singleton.mpr ⟨t⁻¹,by rw [← he',inv_smul_smul₀ ht.ne']⟩
  have hker : LinearMap.ker (Q - LinearMap.id) ≠ ⊤ :=
    fun he => h (sub_eq_zero.mp (LinearMap.ker_eq_top.mp he))
  refine measure_mono_null ?_ (directions_null _ hker)
  intro ω hw
  exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr hw.1)

/-- There are only countably many finite lists of facets. The result also
allows arbitrary linear parts, so no choice of reflection coordinates enters. -/
theorem itinerary_returns_null (hd : 2 ≤ d) {M : ℕ}
    (Q : List (Fin M) → Euc d →ₗ[ℝ] Euc d) (a : List (Fin M) → Euc d) :
    (volume : Measure (Euc d)).toSphere (⋃ w, returns (Q w) (a w)) = 0 :=
  measure_iUnion_null fun w => returns_null hd (Q w) (a w)

/-- A nonzero conserved component of velocity also excludes almost every
return in a cylinder, since returning requires its displacement to vanish. -/
theorem axial_returns_null (ℓ : Euc d →ₗ[ℝ] ℝ) (hℓ : ℓ ≠ 0) :
    (volume : Measure (Euc d)).toSphere
      {ω : Direction d | ∃ t : ℝ, 0 < t ∧ t * ℓ ω.val = 0} = 0 := by
  refine measure_mono_null ?_ (directions_null (LinearMap.ker ℓ)
    (fun h => hℓ (LinearMap.ker_eq_top.mp h)))
  rintro ω ⟨t,ht,he⟩
  exact LinearMap.mem_ker.mpr ((mul_eq_zero.mp he).resolve_left ht.ne')

end Stacks.Polytope
end
