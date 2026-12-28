-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PolyRegular
public import Stacks.PolyRay
public import Drum.Analysis

@[expose] public noncomputable section

open Drum MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace Stacks.Polytope

/-- The two witnesses of regularity give successive strict drops in dimension
for the inverse image of each nonempty exceptional plane. -/
theorem RegularRestrictions.cover_pair {d M : ℕ} {G : Planes d M}
    {D : Directions d M} {T : Stacks.Bounded.Op d} {a : Euc d}
    (h : RegularRestrictions G D T a) {r : ℝ} (hr : 0 < r) (i j : Fin M)
    (hz : ∃ z, ⟪G i, a + T (r • z)⟫ = 1 ∧ ⟪D i j, a + T (r • z)⟫ = 0) :
    ∃ A : AffineSubspace ℝ (Euc d), Module.finrank ℝ A.direction + 2 ≤ d ∧
      ∀ p, ⟪G i, a + T (r • p)⟫ = 1 → ⟪D i j, a + T (r • p)⟫ = 0 → p ∈ A := by
  obtain ⟨z, hg, hd⟩ := hz
  let K (b : Euc d) := LinearMap.ker ((innerₗ (Euc d) b).comp T.toLinearMap)
  let V := K (G i) ⊓ K (D i j)
  refine ⟨AffineSubspace.mk' z V, ?_, ?_⟩
  · obtain ⟨v, hv⟩ := h.2.1 i _ hg
    obtain ⟨w, hw, hw'⟩ := h.2.2 i j _ hg hd
    have h₁ : K (G i) < ⊤ := by
      refine lt_of_le_not_ge le_top fun hle => hv ?_
      change v ∈ K (G i)
      exact hle Submodule.mem_top
    have h₂ : V < K (G i) := by
      refine lt_of_le_not_ge inf_le_left fun hle => hw' ?_
      have hwV : w ∈ V := hle hw
      exact (Submodule.mem_inf.mp hwV).2
    have hdim₁ := Submodule.finrank_lt_finrank_of_lt h₁
    have hdim₂ := Submodule.finrank_lt_finrank_of_lt h₂
    rw [finrank_top, finrank_euclideanSpace_fin] at hdim₁
    rw [AffineSubspace.direction_mk']
    omega
  · intro p hp hq
    have diff (b : Euc d) (he : ⟪b, a + T (r • p)⟫ = ⟪b, a + T (r • z)⟫) :
        p - z ∈ K b := by
      change ⟪b, T (p - z)⟫ = 0
      rw [map_sub, inner_sub_right, sub_eq_zero]
      rw [inner_add_right, inner_add_right, map_smul, map_smul,
        real_inner_smul_right, real_inner_smul_right] at he
      exact mul_left_cancel₀ hr.ne' (add_left_cancel he)
    change p - z ∈ V
    exact Submodule.mem_inf.mpr ⟨diff _ (hp.trans hg.symm), diff _ (hq.trans hd.symm)⟩

/-- Almost every initial point avoids the exceptional planes along the entire
rescaled line of every finite flight. -/
theorem RegularRestrictions.avoid {d M n : ℕ} {G : Planes d M} {D : Directions d M}
    {T : Stacks.Bounded.Op d} {a : Euc d}
    (h : RegularRestrictions G D T a) (r : ℝ) (hr : 0 < r) (B : Mirrors d n) (ω : Direction d) :
    ∀ᵐ x : Euc d ∂volume, ∀ (w : List (Fin n)) (s : ℝ) (y u : Euc d),
      Flight B w x ω.val s y u → ∀ t : ℝ, a + T (r • (y + t • u)) ∉ exceptionalPlanes G D := by
  -- Index only the pairs that occur, so empty inverse images require no dimension bound.
  let I := {ij : Fin M × Fin M // ∃ z,
    ⟪G ij.1, a + T (r • z)⟫ = 1 ∧ ⟪D ij.1 ij.2, a + T (r • z)⟫ = 0}
  choose A hdim hcover using fun ij : I => h.cover_pair hr ij.val.1 ij.val.2 ij.property
  filter_upwards [ae_flight_lines_avoid B ω A hdim] with x hx w s y u hf t
  rintro ⟨i, j, hi, hj⟩
  let ij : I := ⟨(i, j), y + t • u, hi, hj⟩
  exact hx w ij s y u hf t (hcover ij _ hi hj)

end Stacks.Polytope
