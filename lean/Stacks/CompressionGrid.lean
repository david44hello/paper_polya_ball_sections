-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Drum.Proofs.Axial
public import Stacks.Ball
public import Stacks.Ellipsoid
public import Stacks.CompressionSymbol

@[expose] public noncomputable section
open Drum Drum.Axial Real MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace Stacks.Compression

variable {n d m : ℕ}

variable {V H : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {S : Set (Euc n)}

def positions (x y z : V →ₗ[ℝ] H) := x.range ⊔ y.range ⊔ z.range

theorem small (x y z : V →ₗ[ℝ] H) :
    Module.finrank ℝ (positions x y z) ≤ 3 * Module.finrank ℝ V := by
  unfold positions
  have h := Submodule.finrank_sup_add_finrank_inf_eq x.range y.range
  have h' := Submodule.finrank_sup_add_finrank_inf_eq (x.range ⊔ y.range) z.range
  have hx := x.finrank_range_le
  have hy := y.finrank_range_le
  have hz := z.finrank_range_le
  omega

omit [FiniteDimensional ℝ V] in
theorem locations (x y z : V →ₗ[ℝ] H) (v : V) :
    x v ∈ positions x y z ∧ y v ∈ positions x y z ∧ z v ∈ positions x y z :=
  ⟨Submodule.mem_sup_left (Submodule.mem_sup_left (LinearMap.mem_range_self x v)),
   Submodule.mem_sup_left (Submodule.mem_sup_right (LinearMap.mem_range_self y v)),
   Submodule.mem_sup_right (LinearMap.mem_range_self z v)⟩

omit [FiniteDimensional ℝ V] in
theorem fixed (ho : IsOpen S) (x y : V →ₗ[ℝ] RealSpace n)
    (hs : ∀ v, Fits ho (x v) ∧ Fits ho (y v))
    {u : RealSpace n} (hu : u ∈ positions x y ((masked ho).comp (center x y))) :
    Fits ho u := by
  let P := sectionMask S ho.measurableSet
  let K := LinearMap.ker (P.M - LinearMap.id)
  have hk (w : RealSpace n) : w ∈ K ↔ Fits ho w := by
    rw [LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.id_apply,sub_eq_zero]
    rfl
  have hx : x.range ≤ K := by rintro _ ⟨v,rfl⟩; exact (hk _).mpr (hs v).1
  have hy : y.range ≤ K := by rintro _ ⟨v,rfl⟩; exact (hk _).mpr (hs v).2
  have hz : ((masked ho).comp (center x y)).range ≤ K := by
    rintro _ ⟨v,rfl⟩
    exact (hk _).mpr (P.idem _)
  exact (hk _).mp ((sup_le (sup_le hx hy) hz) hu)

theorem reg_bound {ρ : ℝ} (hρ : 0 < ρ) {h : ℝ} (hh : 0 < h)
    (S : Fin m → Set (Plane d)) (ho : ∀ i, IsOpen (S i))
    (p : Fin m → ℝ) (hp : ∀ i, Price d (S i) (3 * Module.finrank ℝ V) (p i))
    (x : Fin (m+1) → V →ₗ[ℝ] RealSpace (d-1))
    (h0 : x 0 = 0) (h1 : x (Fin.last m) = 0)
    (hs : ∀ i v, Fits (ho i) (x i.castSucc v) ∧ Fits (ho i) (x i.succ v))
    (hq : ∀ v : V, v ≠ 0 →
      (∑ i : Fin m, (‖x i.succ v - x i.castSucc v‖^2 / h -
        h * ‖masked (ho i) (mid (x i.castSucc v) (x i.succ v))‖^2)) < 0) :
    π * Module.finrank ℝ V ≤ ∑ i, h * (p i + ρ * (3 * Module.finrank ℝ V)) := by
  let w := fun i : Fin m => (masked (ho i)).comp (center (x i.castSucc) (x i.succ))
  let X := fun i : Fin m => positions (x i.castSucc) (x i.succ) (w i)
  have hX (i : Fin m) : FiniteDimensional ℝ (X i) := by
    unfold X positions
    infer_instance
  let a := fun i => p i + ρ * (3 * Module.finrank ℝ V)
  let O : RealSpace (d-1) →ₗ[ℝ] RealSpace (d-1) := 0
  have he := Flow.finite_phase h hh (metricForm (d-1) ρ)
    (fun u v => by rw [form_apply,form_apply,real_inner_comm v,
      real_inner_comm ((half (d-1)).op v)])
    (fun u hu => by rw [form_diag]; have := norm_pos_iff.mpr hu; positivity)
    X hX (fun _ => O) (fun _ => O) a (fun _ => 0) ?_
    (fun i k f _ _ => by simp [O]) x w h0 h1
    (fun i v => locations _ _ _ v) ?_
  · simpa [a] using he
  · intro i k f hf hf'
    have hcard := (card_frame hf hf').trans (small (x i.castSucc) (x i.succ) (w i))
    have ht := hp i (ho i) k hcard f hf fun j => fixed (ho i) _ _ (hs i) (hf' j)
    simp only [form_diag, Finset.sum_add_distrib]
    apply add_le_add ht
    have hc : (k:ℝ) ≤ 3 * Module.finrank ℝ V := by exact_mod_cast hcard
    simpa [hf.1,mul_comm ρ] using mul_le_mul_of_nonneg_left hc hρ.le
  · intro v hv
    refine lt_of_le_of_lt (Finset.sum_le_sum fun i _ => ?_) (hq v hv)
    have hm : Fits (ho i) (mid (x i.castSucc v) (x i.succ v)) := by
      unfold Fits mid
      rw [map_smul,map_add,(hs i v).1,(hs i v).2]
    simp only [action,O,LinearMap.zero_apply,norm_zero,ne_eq,OfNat.ofNat_ne_zero,
      not_false_eq_true,zero_pow,mul_zero,add_zero,w,LinearMap.comp_apply,center_apply]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left (test_form hρ _ hm) hh.le) _

theorem grid_bound {h : ℝ} (hh : 0 < h)
    (S : Fin m → Set (Plane d)) (ho : ∀ i, IsOpen (S i))
    (p : Fin m → ℝ) (hp : ∀ i, Price d (S i) (3 * Module.finrank ℝ V) (p i))
    (x : Fin (m+1) → V →ₗ[ℝ] RealSpace (d-1))
    (h0 : x 0 = 0) (h1 : x (Fin.last m) = 0)
    (hs : ∀ i v, Fits (ho i) (x i.castSucc v) ∧ Fits (ho i) (x i.succ v))
    (hq : ∀ v : V, v ≠ 0 →
      (∑ i : Fin m, (‖x i.succ v - x i.castSucc v‖^2 / h -
        h * ‖masked (ho i) (mid (x i.castSucc v) (x i.succ v))‖^2)) < 0) :
    π * Module.finrank ℝ V ≤ ∑ i, h * p i := by
  let f := fun ρ : ℝ => ∑ i, h * (p i + ρ * (3 * Module.finrank ℝ V))
  have hc : Continuous f := by unfold f; fun_prop
  have he : π * Module.finrank ℝ V ≤ f 0 := by
    refine ge_of_tendsto (hc.continuousWithinAt (x := 0) (s := Ioi 0)) ?_
    filter_upwards [self_mem_nhdsWithin] with ρ hρ
    exact reg_bound hρ hh S ho p hp x h0 h1 hs hq
  simpa [f] using he

end Stacks.Compression
