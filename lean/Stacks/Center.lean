-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Stacks.StretchSpectral
public import Stacks.Polytope

@[expose] public noncomputable section
open Drum MeasureTheory
namespace Stacks.Stretch
variable {d : ℕ}

theorem area_translate (S : Domain d) (z : Euc d) :
    area (translateSet S z) = area S := by
  let f : Euc d → Euc d := fun x => x-z
  have hf : Isometry f := Isometry.of_dist_eq fun x y => dist_sub_right _ _ _
  have hsur : Function.Surjective f := fun y => ⟨y+z, add_sub_cancel_right y z⟩
  have ho : IsOpenMap f := by
    simpa [f, sub_eq_add_neg] using (Homeomorph.addRight (-z)).isOpenMap
  have hfr : frontier (translateSet S z) = f ⁻¹' frontier S :=
    (ho.preimage_frontier_eq_frontier_preimage hf.continuous S).symm
  unfold area
  rw [hfr, hf.hausdorffMeasure_preimage (.inr hsur), Set.range_eq_univ.mpr hsur, Set.inter_univ]

theorem count_translate (S : Domain d) (z : Euc d) (k : ℝ) :
    count (translateSet S z) k = count S k := by
  classical
  have hne : translateSet S z = ∅ ↔ S = ∅ := by
    constructor
    · intro h
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hmem : x+z ∈ translateSet S z := by simpa [translateSet] using hx
      simp [h] at hmem
    · rintro rfl
      simp [translateSet]
  simp only [count, dirichletCount, hne, dirichletEig0_translateSet]

/-- Theorem A1.3, including arbitrary centers with the same threshold. -/
theorem theorem_A1_3 (tr : LocalPatches d) :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ x : Test d, x.U = ball d → x.short = 1 →
      K ≤ x.k → ∀ z : Euc d,
      let S := translateSet x.D z
      |count S x.k - c d * vol S * x.k ^ d +
        c (d-1)/4 * area S * x.k ^ (d-1)| ≤ ε * (vol S * x.k ^ (d-1)) := by
  intro ε hε
  obtain ⟨K, hK⟩ := ellipsoid_weyl tr.traces ε hε
  refine ⟨K, fun x hx hs hfreq z => ?_⟩
  dsimp only
  rw [count_translate, vol_translateSet, area_translate]
  exact hK x hx hs hfreq

/-- Use one planar count input in both smooth and polyhedral arguments. -/
theorem polytope_planar (tw : PlanarCount) : Stacks.Polytope.SectionBound 2 := by
  intro S hne ho hb hc E hE
  have h := tw S ⟨ho,hb,ho.measure_pos volume hne⟩ hc (Real.sqrt E) (Real.sqrt_pos.mpr hE)
  unfold count phase at h
  rw [Real.sq_sqrt hE.le] at h
  rw [Real.sq_sqrt hE.le]
  exact h

end Stacks.Stretch
