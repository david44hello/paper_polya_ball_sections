-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Stacks.PolytopeReturns

@[expose] public noncomputable section

open Drum MeasureTheory Set
open scoped RealInnerProductSpace

namespace Stacks.Polytope

/-! ### Finite specular flights between affine hyperplanes -/

variable {d M : ℕ}

/-- The plane with label `i` has equation `⟪normal i, x⟫ = offset i`. -/
structure Mirrors (d M : ℕ) where
  normal : Fin M → Euc d
  offset : Fin M → ℝ
  unit : ∀ i, ‖normal i‖ = 1

/-- A body's supporting planes, with their original labels. -/
def Body.mirrors (P : Body d M) : Mirrors d P.n := ⟨P.normal, P.offset, P.unit⟩

namespace Mirrors

variable (P : Mirrors d M)

/-- Reflection of velocities in the subspace perpendicular to the normal. -/
def reflect (i : Fin M) : Euc d ≃ₗᵢ[ℝ] Euc d :=
  (ℝ ∙ P.normal i)ᗮ.reflection

theorem reflect_apply (i : Fin M) (v : Euc d) :
    P.reflect i v = v - (2 * ⟪P.normal i, v⟫) • P.normal i := by
  have ht : v - ⟪P.normal i, v⟫ • P.normal i ∈ (ℝ ∙ P.normal i)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, P.unit]
    ring
  have hf := Submodule.reflection_mem_subspace_eq_self ht
  rw [map_sub, map_smul, Submodule.reflection_orthogonalComplement_singleton_eq_neg,
    smul_neg, sub_neg_eq_add] at hf
  rw [reflect, eq_sub_of_add_eq hf, two_mul, add_smul, sub_sub]

theorem reflect_reflect (i : Fin M) (v : Euc d) :
    P.reflect i (P.reflect i v) = v :=
  Submodule.reflection_reflection _ _

/-- The affine reflection sends `x` to `P.reflect i x + P.shift i`. -/
def shift (i : Fin M) : Euc d := (2 * P.offset i) • P.normal i

theorem fix_hit (i : Fin M) {x : Euc d} (hit : ⟪P.normal i, x⟫ = P.offset i) :
    P.reflect i x + P.shift i = x := by
  rw [P.reflect_apply, hit, shift, sub_add_cancel]

/-- The first mirror acts last on the final velocity. -/
def unfoldLinear : List (Fin M) → Euc d →ₗ[ℝ] Euc d
  | [] => LinearMap.id
  | i :: w => (P.reflect i).toLinearEquiv.toLinearMap.comp (unfoldLinear w)

/-- Translation part of the same composition of affine reflections. -/
def unfoldOffset : List (Fin M) → Euc d
  | [] => 0
  | i :: w => P.reflect i (unfoldOffset w) + P.shift i

end Mirrors

/-- A flight with chronological itinerary, initial position and velocity, total
time, and final position and velocity. Each bounce requires an actual hit.
Allowing zero times includes simultaneous hits and stopping at a mirror.
No condition on unrecorded planes or containment in a body is needed. -/
inductive Flight (P : Mirrors d M) :
    List (Fin M) → Euc d → Euc d → ℝ → Euc d → Euc d → Prop where
  | free {x v : Euc d} {t : ℝ} (ht : 0 ≤ t) :
      Flight P [] x v t (x + t • v) v
  | bounce {i : Fin M} {w : List (Fin M)} {x v y u : Euc d} {s t : ℝ}
      (hs : 0 ≤ s) (hit : ⟪P.normal i, x + s • v⟫ = P.offset i)
      (tail : Flight P w (x + s • v) (P.reflect i v) t y u) :
      Flight P (i :: w) x v (s + t) y u

namespace Flight

variable {P : Mirrors d M} {w : List (Fin M)} {x v y u : Euc d} {T : ℝ}

theorem time_nonneg (h : Flight P w x v T y u) : 0 ≤ T := by
  induction h with
  | free ht => exact ht
  | bounce hs _ _ ih => exact add_nonneg hs ih

theorem speed (h : Flight P w x v T y u) : ‖u‖ = ‖v‖ := by
  induction h with
  | free _ => rfl
  | bounce _ _ _ ih => exact ih.trans (LinearIsometryEquiv.norm_map _ _)

/-- A flight can be stopped at any intermediate time. In particular, the
endpoint theorems apply to cuts through a leg and to cuts at a mirror. -/
theorem split_time (h : Flight P w x v T y u) {r : ℝ} (hr : 0 ≤ r) (hle : r ≤ T) :
    ∃ (p q : List (Fin M)) (z b : Euc d), w = p ++ q ∧
      Flight P p x v r z b ∧ Flight P q z b (T - r) y u := by
  have seg (x v : Euc d) (r s : ℝ) : x + r • v + (s - r) • v = x + s • v := by
    rw [add_assoc, ← add_smul, show r + (s - r) = s by ring]
  induction h generalizing r with
  | @free x v t _ =>
    refine ⟨[], [], x + r • v, v, rfl, .free hr, ?_⟩
    simpa only [seg] using
      (Flight.free (P := P) (x := x + r • v) (v := v) (sub_nonneg.mpr hle))
  | @bounce i w x v y u s t hs hit tail ih =>
    rcases le_total r s with hrs | hsr
    · refine ⟨[], i :: w, x + r • v, v, rfl, .free hr, ?_⟩
      rw [show s + t - r = s - r + t by ring]
      exact .bounce (sub_nonneg.mpr hrs) (by rwa [seg]) (by rwa [seg])
    · obtain ⟨p, q, z, b, hw, h₁, h₂⟩ :=
        ih (sub_nonneg.mpr hsr) (by linarith)
      refine ⟨i :: p, q, z, b, by rw [hw, List.cons_append], ?_, ?_⟩
      · simpa only [show s + (r - s) = r by ring] using Flight.bounce hs hit h₁
      · rw [show s + t - r = t - (r - s) by ring]
        exact h₂

/-- After unfolding the tail, reflection in the first mirror fixes the point
of impact and undoes the velocity change. Both maps depend only on the word
and the mirrors, even when the same word admits many different flight times. -/
theorem unfold (h : Flight P w x v T y u) :
    P.unfoldLinear w y + P.unfoldOffset w = x + T • v ∧ P.unfoldLinear w u = v := by
  induction h with
  | free _ => simp [Mirrors.unfoldLinear, Mirrors.unfoldOffset]
  | @bounce i w x v y u s t _ hit _ ih =>
    constructor
    · change P.reflect i (P.unfoldLinear w y) +
        (P.reflect i (P.unfoldOffset w) + P.shift i) = _
      rw [← add_assoc, ← map_add, ih.1, map_add, map_smul, P.reflect_reflect,
        add_right_comm, P.fix_hit i hit, add_smul, add_assoc]
    · change P.reflect i (P.unfoldLinear w u) = _
      rw [ih.2, P.reflect_reflect]

end Flight

/-- Directions admitting a positive-time return to the same phase point
for some starting position and some finite itinerary. -/
def phaseReturns (P : Mirrors d M) : Set (Direction d) :=
  {ω | ∃ (x : Euc d) (w : List (Fin M)) (T : ℝ), 0 < T ∧ Flight P w x ω.val T x ω.val}

theorem phase_returns_null (hd : 2 ≤ d) (P : Mirrors d M) :
    (volume : Measure (Euc d)).toSphere (phaseReturns P) = 0 := by
  refine measure_mono_null ?_ (itinerary_returns_null hd P.unfoldLinear P.unfoldOffset)
  rintro ω ⟨x, w, T, hT, h⟩
  obtain ⟨hp, hv⟩ := h.unfold
  exact mem_iUnion.mpr ⟨w, hv, x, T, hT, hp.symm⟩

/-- The exceptional set of initial directions is uniform in the starting point. -/
theorem ae_no_phase_return (hd : 2 ≤ d) (P : Mirrors d M) :
    ∀ᵐ ω : Direction d ∂(volume : Measure (Euc d)).toSphere,
      ∀ (x : Euc d) (w : List (Fin M)) (T : ℝ), 0 < T → ¬ Flight P w x ω.val T x ω.val := by
  refine ae_iff.mpr (measure_mono_null ?_ (phase_returns_null hd P))
  intro ω h
  by_contra hn
  exact h fun x w T hT hf => hn ⟨x, w, T, hT, hf⟩

/-! ### Avoidance of affine subspaces of codimension at least two -/

/-- For a fixed direction, hitting an affine set after unfolding confines the
starting position to a translate of the sum of two spaces. Mapping the target
cannot increase its dimension, and varying the travel time adds at most one. -/
theorem unfolded_hits_null (ω : Direction d) (Q : Euc d →ₗ[ℝ] Euc d) (a : Euc d)
    (A : AffineSubspace ℝ (Euc d)) (hA : Module.finrank ℝ A.direction + 2 ≤ d) :
    volume {x : Euc d | ∃ y ∈ A, ∃ t : ℝ, x + t • ω.val = Q y + a} = 0 := by
  by_cases hex : ∃ p, p ∈ A
  swap
  · simp [not_exists.mp hex]
  obtain ⟨p, hp⟩ := hex
  let V := A.direction.map Q ⊔ ℝ ∙ ω.val
  have hproper : V ≠ ⊤ := by
    intro hV
    unfold V at hV
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq (A.direction.map Q) (ℝ ∙ ω.val)
    have hmap := Submodule.finrank_map_le Q A.direction
    have hn : ω.val ≠ 0 := Metric.ne_of_mem_sphere ω.property one_ne_zero
    rw [hV, finrank_top, finrank_euclideanSpace_fin, finrank_span_singleton hn] at hsup
    omega
  have hnull : volume ((fun x => x + -(Q p + a)) ⁻¹' (V : Set (Euc d))) = 0 := by
    rw [measure_preimage_add_right, Measure.addHaar_submodule volume V hproper]
  refine measure_mono_null ?_ hnull
  rintro x ⟨y, hy, t, he⟩
  change x + -(Q p + a) ∈ V
  refine Submodule.mem_sup.mpr ⟨Q (y - p), ?_, (-t) • ω.val, ?_, ?_⟩
  · exact Submodule.mem_map.mpr ⟨y - p, AffineSubspace.vsub_mem_direction hy hp, rfl⟩
  · exact Submodule.mem_span_singleton.mpr ⟨-t, rfl⟩
  · rw [map_sub, neg_smul, eq_sub_of_add_eq he]
    abel

/-- Almost every start avoids all the prescribed targets on the entire line
of every leg. Take the flight up to the beginning of the leg, with a zero
final segment, and vary `s`. The empty word covers the initial leg. -/
theorem ae_flight_lines_avoid {ι : Type*} [Countable ι] (P : Mirrors d M) (ω : Direction d)
    (A : ι → AffineSubspace ℝ (Euc d)) (hA : ∀ i, Module.finrank ℝ (A i).direction + 2 ≤ d) :
    ∀ᵐ x : Euc d ∂volume, ∀ (w : List (Fin M)) (i : ι) (T : ℝ) (y u : Euc d),
      Flight P w x ω.val T y u → ∀ s : ℝ, y + s • u ∉ A i := by
  refine ae_all_iff.mpr fun w => ae_all_iff.mpr fun i => ?_
  refine ae_iff.mpr (measure_mono_null ?_
    (unfolded_hits_null ω (P.unfoldLinear w) (P.unfoldOffset w) (A i) (hA i)))
  intro x hx
  by_contra hn
  apply hx
  intro T y u h s hy
  refine hn ⟨y + s • u, hy, T + s, ?_⟩
  obtain ⟨hp, hv⟩ := h.unfold
  rw [map_add, map_smul, hv, add_right_comm _ (s • ω.val), hp, add_smul, add_assoc]

/-- In particular, no finite flight can end on any of the prescribed sets.
This includes stopping at a hit, either before or after reflecting. -/
theorem ae_flight_avoid {ι : Type*} [Countable ι] (P : Mirrors d M) (ω : Direction d)
    (A : ι → AffineSubspace ℝ (Euc d)) (hA : ∀ i, Module.finrank ℝ (A i).direction + 2 ≤ d) :
    ∀ᵐ x : Euc d ∂volume, ∀ (w : List (Fin M)) (T : ℝ) (y u : Euc d),
      Flight P w x ω.val T y u → ∀ i, y ∉ A i := by
  filter_upwards [ae_flight_lines_avoid P ω A hA] with x hx w T y u h i
  simpa using hx w i T y u h 0

end Stacks.Polytope
