-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PolyPlanes
public import Drum.Analysis

@[expose] public noncomputable section

open Drum Set Filter MeasureTheory
open scoped RealInnerProductSpace Pointwise

namespace Stacks.Polytope

variable {d M : ℕ}

def RegularRestrictions (G : Planes d M) (D : Fin M → Fin M → Euc d) (T : Stacks.Bounded.Op d) (a : Euc d) : Prop :=
  (∃ u, a + T u ∈ cell G) ∧
  (∀ i u, ⟪G i,a + T u⟫ = 1 → ∃ v, ⟪G i,T v⟫ ≠ 0) ∧
  (∀ i j u, ⟪G i,a + T u⟫ = 1 → ⟪D i j,a + T u⟫ = 0 →
     ∃ v, ⟪G i,T v⟫ = 0 ∧ ⟪D i j,T v⟫ ≠ 0)

/-- Translating back along a fiber puts the base point in the closure of the
convex set of base points whose fibers meet the open cell. -/
private theorem ae_meets_cell (G : Planes d M) (T : Stacks.Bounded.Op d) :
    ∀ᵐ a, (∃ v, a + T v ∈ closure (cell G)) → ∃ u, a + T u ∈ cell G := by
  let S := {a | ∃ u, a + T u ∈ cell G}
  have hc : Convex ℝ S := by
    rintro x ⟨u,hu⟩ y ⟨v,hv⟩ r s hr hs hrs
    refine ⟨r • u + s • v, ?_⟩
    rw [map_add, map_smul, map_smul, add_add_add_comm, ← smul_add, ← smul_add]
    exact cell_convex G hu hv hr hs hrs
  have hf : ∀ᵐ a, a ∉ frontier S := by
    rw [ae_iff]
    simpa only [not_not, ofPred_mem_eq] using hc.addHaar_frontier volume
  filter_upwards [hf] with a ha
  rintro ⟨v,hv⟩
  have hsub : cell G ⊆ (fun x => x - T v) ⁻¹' closure S := by
    intro x hx
    change x - T v ∈ closure S
    exact subset_closure ⟨v, by simpa using hx⟩
  have h := closure_minimal hsub
    (isClosed_closure.preimage (continuous_id.sub continuous_const)) hv
  change a + T v - T v ∈ closure S at h
  rw [add_sub_cancel_right] at h
  by_contra hn
  exact ha ⟨h, fun hi => hn (interior_subset hi)⟩

/-- A nontrivial affine equation has a null solution set, including when it is empty. -/
private theorem ae_avoid_level (n : Euc d) (b : ℝ) (h : n = 0 → b ≠ 0) :
    ∀ᵐ a, ⟪n,a⟫ ≠ b := by
  by_cases hex : ∃ x, ⟪n,x⟫ = b
  · obtain ⟨x,hx⟩ := hex
    have hn : n ≠ 0 := by
      intro he
      exact h he (by rw [← hx, he, inner_zero_left])
    let V := LinearMap.ker (innerₗ (Euc d) n)
    have hV : V ≠ ⊤ := by
      intro ht
      have hnn : n ∈ V := by rw [ht]; trivial
      change ⟪n,n⟫ = 0 at hnn
      rw [real_inner_self_eq_norm_sq] at hnn
      exact (sq_pos_of_pos (norm_pos_iff.mpr hn)).ne' hnn
    have hv : volume ((fun y => y + -x) ⁻¹' (V : Set (Euc d))) = 0 := by
      rw [measure_preimage_add_right, Measure.addHaar_submodule volume V hV]
    rw [ae_iff]
    refine measure_mono_null ?_ hv
    intro y hy
    have he : ⟪n,y⟫ = b := not_not.mp hy
    change ⟪n,y + -x⟫ = 0
    rw [← sub_eq_add_neg, inner_sub_right, he, hx, sub_self]
  exact ae_of_all _ fun a ha => hex ⟨a,ha⟩

/-- Fix a direction with first pairing one before choosing the base point.
Subtracting its multiple makes the test direction tangent to the first wall. -/
private theorem ae_pair_direction (g n : Euc d) (T : Stacks.Bounded.Op d) (hn : ‖n‖ = 1) :
    ∀ᵐ a, (∃ w, ⟪g,T w⟫ ≠ 0) → ∀ u, ⟪g,a + T u⟫ = 1 → ⟪n,a + T u⟫ = 0 →
      ∃ v, ⟪g,T v⟫ = 0 ∧ ⟪n,T v⟫ ≠ 0 := by
  by_cases hw : ∃ w, ⟪g,T w⟫ ≠ 0
  · obtain ⟨w,hw⟩ := hw
    let e := ⟪g,T w⟫⁻¹ • w
    have he : ⟪g,T e⟫ = 1 := by
      unfold e
      rw [map_smul, real_inner_smul_right, inv_mul_cancel₀ hw]
    let c := ⟪n,T e⟫
    have h : n - c • g = 0 → -c ≠ 0 := by
      intro hz hc
      have hc' : c = 0 := neg_eq_zero.mp hc
      rw [hc', zero_smul, sub_zero] at hz
      rw [hz, norm_zero] at hn
      exact zero_ne_one hn
    filter_upwards [ae_avoid_level (n - c • g) (-c) h] with a ha _ u hg hu
    refine ⟨u - ⟪g,T u⟫ • e, ?_, ?_⟩
    · rw [map_sub, map_smul, inner_sub_right, real_inner_smul_right, he, mul_one, sub_self]
    intro hz
    rw [map_sub, map_smul, inner_sub_right, real_inner_smul_right] at hz
    rw [inner_add_right] at hg hu
    apply ha
    rw [inner_sub_left, real_inner_smul_left]
    unfold c
    linear_combination hu - hz - ⟪n,T e⟫ * hg
  exact ae_of_all _ fun _ h => (hw h).elim

theorem restrictions (G : Planes d M) (D : Fin M → Fin M → Euc d) (T : Stacks.Bounded.Op d)
    (hD : ∀ i j, ‖D i j‖ = 1) :
    ∀ᵐ a, (∃ v, a + T v ∈ closure (cell G)) → RegularRestrictions G D T a := by
  filter_upwards [ae_meets_cell G T, ae_all_iff.mpr fun i =>
    ae_all_iff.mpr fun j => ae_pair_direction (G i) (D i j) T (hD i j)] with a ha hp h
  obtain ⟨w,hw⟩ := ha h
  have cross : ∀ i u, ⟪G i,a + T u⟫ = 1 → ∃ v, ⟪G i,T v⟫ ≠ 0 := by
    intro i u hu
    refine ⟨u - w, ?_⟩
    rw [map_sub, inner_sub_right]
    have hi := hw i
    rw [inner_add_right] at hi hu
    linarith
  exact ⟨⟨w,hw⟩, cross, fun i j u hu => hp i j (cross i u hu) u hu⟩

end Stacks.Polytope
