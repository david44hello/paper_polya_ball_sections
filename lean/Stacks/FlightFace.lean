-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.FlightFirst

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

structure Face (P : ℕ → Body d M) (U : Set (Euc d)) (B : Mirrors d m)
    (x : Euc d) (l : Fin m) (i : ∀ j, Fin (P j).n) : Prop where
  hit : ⟪B.normal l,x⟫ = B.offset l
  half : ∀ᶠ z in 𝓝 x, z ∈ U ↔ ⟪B.normal l,z⟫ < B.offset l
  flat : FlatAt P x i
  normal : Tendsto (fun j => (P j).normal (i j)) atTop (𝓝 (B.normal l))
  offset : Tendsto (fun j => (P j).offset (i j)) atTop (𝓝 (B.offset l))

structure Scene (P : ℕ → Body d M) (U Z : Set (Euc d)) (B : Mirrors d m) : Prop where
  domain : IsOpen U
  thick : ∀ x ∈ U, Thick P x
  regular : ∀ x ∈ frontier U, x ∉ Z → ∃ l i, Face P U B x l i

theorem Face.fixed (H : Face P U B x l i) :
    Tendsto (fun j => (P j).image (i j) x) atTop (𝓝 x) := by
  have h := (H.offset.sub (H.normal.inner (tendsto_const_nhds (x := x)))).const_mul (2:ℝ)
  rw [H.hit,sub_self,mul_zero] at h
  simpa only [Body.image_eq,Body.gap,zero_smul,add_zero] using
    (h.smul H.normal).const_add x

theorem Face.turn_state (H : Face P U B x l i) (hy : State Y w x u) :
    State (turn P i Y) w x (B.reflect l u) := by
  constructor
  · apply tendsto_iff_dist_tendsto_zero.mpr
    have h := (tendsto_iff_dist_tendsto_zero.mp hy.1).add
      (tendsto_iff_dist_tendsto_zero.mp H.fixed)
    rw [zero_add] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun j => dist_nonneg) fun j => ?_
    change dist ((P j).image (i j) (Y j).c) x ≤ _
    exact (dist_triangle _ ((P j).image (i j) x) _).trans_eq (by
      rw [((P j).image_isometry _).dist_eq])
  have hh := hy.2.sub (((H.normal.inner hy.2).const_mul (2:ℝ)).smul H.normal)
  rw [Mirrors.reflect_apply]
  refine hh.congr' (.of_forall fun j => ?_)
  change _ = ((P j).mirrors.reflect (i j)).symm ((Y j).A.symm w)
  have he (v) : ((P j).mirrors.reflect (i j)).symm v = (P j).mirrors.reflect (i j) v := by
    apply ((P j).mirrors.reflect (i j)).injective
    rw [LinearIsometryEquiv.apply_symm_apply,Mirrors.reflect_reflect]
  rw [he,Mirrors.reflect_apply]
  rfl

theorem Face.outward {r : ℝ} (H : Face P U B (x+r • u) l i) (hr : 0 < r)
    (hc : ∀ h ∈ Ioo 0 r, x + h • u ∈ U) : 0 < ⟪B.normal l,u⟫ := by
  have h := (show Continuous (fun z : ℝ => x + z • u) from by fun_prop)
  have ht := (h.continuousWithinAt (x := r) (s := Iio r)).tendsto.eventually H.half
  obtain ⟨s,hs,he⟩ := (ht.and (show ∀ᶠ z in 𝓝[<] r, z ∈ Ioo 0 r from Ioo_mem_nhdsLT hr)).exists
  have hx := hs.mp (hc s he)
  have hi := H.hit
  rw [inner_add_right,real_inner_smul_right] at hx hi
  by_contra! hn
  linarith [mul_le_mul_of_nonpos_right he.2.le hn]

theorem Face.enter (H : Face P U B x l i) (hu : 0 < ⟪B.normal l,u⟫) :
    Enter U x (B.reflect l u) := by
  have he : ⟪B.normal l,B.reflect l u⟫ = -⟪B.normal l,u⟫ := by
    rw [Mirrors.reflect_apply,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,B.unit]
    ring
  filter_upwards [(line_limit x (B.reflect l u)).eventually H.half,eventually_mem_nhdsWithin] with r hr hp
  rw [hr,inner_add_right,real_inner_smul_right,H.hit,he,mul_neg]
  linarith only [mul_pos (mem_Ioi.mp hp) hu]

end Stacks.Packets
