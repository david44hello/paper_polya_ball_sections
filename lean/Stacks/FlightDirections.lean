-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.FlightTravel
public import Stacks.PacketAvoid

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Stacks.Polytope Metric
open scoped RealInnerProductSpace
namespace Stacks.Packets
variable {d M : ℕ} {P : ℕ → Body d M} {c w : Euc d} {t T δ : ℝ}
    {F : ℕ → ℝ → Place d}

variable {Y : ℕ → Place d} {x u : Euc d} {i : ∀ j, Fin (P j).n}

variable {s : ℝ} {G : ℕ → ℝ → Place d}

variable {m : ℕ} {B : Mirrors d m} {U Z : Set (Euc d)} {l : Fin m}

theorem unfolded_avoid (c : Euc d) (Q : Euc d →ₗ[ℝ] Euc d) (a : Euc d)
    (A : AffineSubspace ℝ (Euc d)) (hA : Module.finrank ℝ A.direction + 2 ≤ d) :
    ∀ᵐ ω : Direction d ∂(volume : Measure (Euc d)).toSphere,
      ∀ s : ℝ, s ≠ 0 → ∀ y ∈ A, c + s • ω.val ≠ Q y + a := by
  by_cases hx : ∃ p, p ∈ A
  swap
  · exact .of_forall fun _ _ _ y hy => (hx ⟨y,hy⟩).elim
  obtain ⟨p,hp⟩ := hx
  let z := Q p + a - c
  let V := A.direction.map Q ⊔ ℝ ∙ z
  have ht : V ≠ ⊤ := by
    intro h
    unfold V at h
    have hh := Submodule.finrank_sup_add_finrank_inf_eq (A.direction.map Q) (ℝ ∙ z)
    have hm := Submodule.finrank_map_le Q A.direction
    have hn : Module.finrank ℝ (ℝ ∙ z) ≤ 1 := by
      by_cases hz : z = 0
      · rw [Submodule.span_singleton_eq_bot.mpr hz,finrank_bot];omega
      rw [finrank_span_singleton hz]
    rw [h,finrank_top,finrank_euclideanSpace_fin] at hh
    omega
  have he : ∀ᵐ ω : Direction d ∂(volume : Measure (Euc d)).toSphere, ω.val ∉ V :=
    ae_iff.mpr (measure_mono_null (fun _ h => not_not.mp h) (directions_null V ht))
  filter_upwards [he] with ω hw s hs y hy h
  have hmem : s • ω.val ∈ V := by
    refine Submodule.mem_sup.mpr ⟨Q (y-p),Submodule.mem_map.mpr
      ⟨y-p,AffineSubspace.vsub_mem_direction hy hp,rfl⟩,z,Submodule.mem_span_singleton_self z,?_⟩
    rw [eq_sub_of_add_eq' h,map_sub]
    unfold z
    abel
  exact hw (by simpa only [inv_smul_smul₀ hs] using V.smul_mem s⁻¹ hmem)

theorem fixed_avoid (B : Mirrors d m) (c : Euc d)
    (A : AffineSubspace ℝ (Euc d)) (hA : Module.finrank ℝ A.direction + 2 ≤ d) :
    ∀ᵐ ω : Direction d ∂(volume : Measure (Euc d)).toSphere, ∀ v : Euc d,
      (v = ω.val ∨ v = -ω.val) → ∀ (word : List (Fin m)) (s : ℝ), 0 < s →
      ∀ y u, Flight B word c v s y u → y ∉ A := by
  filter_upwards [ae_all_iff.mpr fun word => unfolded_avoid c (B.unfoldLinear word)
    (B.unfoldOffset word) A hA] with ω h v hv word s hs y u hf hy
  rcases hv with rfl|rfl
  · exact h word s hs.ne' y hy hf.unfold.1.symm
  apply h word (-s) (neg_ne_zero.mpr hs.ne') y hy
  simpa only [smul_neg,neg_smul] using hf.unfold.1.symm

theorem zero_flight {word : List (Fin m)} (h : Flight B word c w t x u) (ht : t = 0) : x = c := by
  induction h with
  | free _ => simp [ht]
  | bounce ha _ ht' ih =>
    have hh := ht'.time_nonneg
    rw [ih (by linarith)]
    simp [show _ = (0:ℝ) from le_antisymm (by linarith) ha]

end Stacks.Packets
