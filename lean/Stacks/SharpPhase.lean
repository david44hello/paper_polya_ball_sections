-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Stacks.Kinetic
public import Stacks.SplitTrace
public import Stacks.Grid
public import Drum.Proofs.AxialFinite

@[expose] public noncomputable section
open Drum Drum.Axial Real Filter Topology Set
open scoped RealInnerProductSpace

namespace Stacks.Kinetic
variable {H V : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [AddCommGroup V] [Module ℝ V] {L : Free H}

/-- The two endpoints suffice. The dual test stays inside the transformed
local space by orthogonal projection. -/
def space (L : Free H) (x y : V →ₗ[ℝ] H) :=
  (x.range ⊔ y.range).map (attenuate L.P)

theorem left_mem (x y : V →ₗ[ℝ] H) (v : V) : attenuate L.P (x v) ∈ space L x y :=
  Submodule.mem_map.mpr ⟨x v,Submodule.mem_sup_left (LinearMap.mem_range_self x v),rfl⟩

theorem right_mem (x y : V →ₗ[ℝ] H) (v : V) : attenuate L.P (y v) ∈ space L x y :=
  Submodule.mem_map.mpr ⟨y v,Submodule.mem_sup_right (LinearMap.mem_range_self y v),rfl⟩

theorem supported (J : Slab L) (x y : V →ₗ[ℝ] H)
    (h : ∀ v, x v ∈ J.support ∧ y v ∈ J.support) :
    ∀ u ∈ space L x y, restore L.P u ∈ J.support := by
  intro u hu
  obtain ⟨w,hw,rfl⟩ := Submodule.mem_map.mp hu
  rw [restore_attenuate]
  have ha : x.range ≤ J.support := by rintro _ ⟨v,rfl⟩; exact (h v).1
  have hb : y.range ≤ J.support := by rintro _ ⟨v,rfl⟩; exact (h v).2
  exact (sup_le ha hb) hw

variable (X : Submodule ℝ H) [FiniteDimensional ℝ X]

theorem compare_action {h ρ : ℝ} (hh : 0 < h) (hρ : 0 < ρ) (J : Slab L)
    {u v : H} (hu : attenuate L.P u ∈ X) (hv : attenuate L.P v ∈ X)
    (hs : ∀ z ∈ X, restore L.P z ∈ J.support) :
    action h (form L ρ) (errorMap X J) (innerMap J)
      (attenuate L.P u) (attenuate L.P v) (aux X J (mid u v)) ≤ Grid.sharpAction h J u v := by
  have hx : attenuate L.P (mid u v) ∈ X := by
    rw [← map_mid]
    exact X.smul_mem _ (X.add_mem hu hv)
  have hy := hs _ hx
  rw [restore_attenuate] at hy
  rw [action, Grid.sharpAction, map_mid, ← map_sub, norm_attenuate]
  apply sub_le_sub le_rfl
  apply mul_le_mul_of_nonneg_left _ hh.le
  have ht : ‖innerMap J (attenuate L.P (mid u v))‖ ^ 2 =
      5/6 * ‖J.inside (mid u v)‖ ^ 2 := by
    simp only [innerMap, LinearMap.smul_apply, LinearMap.comp_apply, restore_attenuate,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5/6)]
  rw [ht]
  linarith only [aux_form X J hρ hy hx hs, sharp_mod J hy]

theorem charges (J : Slab L) {ρ : ℝ} (hρ : 0 < ρ)
    (hs : ∀ z ∈ X, restore L.P z ∈ J.support) :
    ∃ a b : ℝ, a+b ≤ Grid.sharpSpeed J + ρ * Module.finrank ℝ X ∧
      (∀ m (f : Fin m → H), Orthonormal ℝ f → (∀ j, f j ∈ X) →
        ∑ j, form L ρ (f j) (f j) ≤ a) ∧
      (∀ m (f : Fin m → H), Normal (form L ρ) f → (∀ j, f j ∈ X) →
        ∑ j, (‖errorMap X J (f j)‖^2 + 3 * ‖innerMap J (f j)‖^2) ≤ b) := by
  obtain ⟨a,b,hab,ha,hb⟩ :=
    SplitTrace.split_trace (B J) (B_bound J) (Q X) (Q_sq X)
  refine ⟨a + ρ * Module.finrank ℝ X, b + 5/2 * (J.minus-J.cross), ?_, ?_, ?_⟩
  · unfold Grid.sharpSpeed
    linarith only [hab]
  · intro m f hf hx
    have hv : ∑ i, ‖L.S (restore L.P (f i))‖^2 ≤ a := by
      apply transpose_sum hf ha
      exact fun i z => (B_adj J (hs _ (hx i)) z).trans (Q_inner X (hx i) (B J z)).symm
    simp only [form_apply,real_inner_self_eq_norm_sq, Finset.sum_add_distrib]
    apply add_le_add hv
    have he : (m:ℝ) ≤ Module.finrank ℝ X := by exact_mod_cast card_frame hf hx
    simpa [hf.1, mul_comm ρ] using mul_le_mul_of_nonneg_left he hρ.le
  · intro m f hf _
    have hshort := form_short L hρ hf
    have hi := J.insideHS _ (fun j => restore L.P (f j)) hshort
    rw [Finset.sum_add_distrib]
    refine add_le_add (hb _ _ hshort) ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ) ≤ 5/2))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    simp only [innerMap, LinearMap.smul_apply, LinearMap.comp_apply, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5/6)]
    exact le_of_eq (by ring)

variable [FiniteDimensional ℝ V] {n : ℕ}

instance finite_space (L : Free H) (x y : V →ₗ[ℝ] H) : FiniteDimensional ℝ (space L x y) := by
  unfold space
  infer_instance

theorem regularized_price {h ρ : ℝ} (hh : 0 < h) (hρ : 0 < ρ)
    (J : Fin n → Slab L) (x : Fin (n+1) → V →ₗ[ℝ] H)
    (h0 : x 0 = 0) (h1 : x (Fin.last n) = 0)
    (hs : ∀ i v, x i.castSucc v ∈ (J i).support ∧ x i.succ v ∈ (J i).support)
    (hneg : ∀ v : V, v ≠ 0 →
      (∑ i : Fin n, Grid.sharpAction h (J i) (x i.castSucc v) (x i.succ v)) < 0) :
    π * Module.finrank ℝ V ≤ ∑ i, h * (Grid.sharpSpeed (J i) +
      ρ * Module.finrank ℝ (space L (x i.castSucc) (x i.succ))) := by
  let X := fun i : Fin n => space L (x i.castSucc) (x i.succ)
  have hX (i : Fin n) := supported (J i) _ _ (hs i)
  choose a b price first second using fun i : Fin n => charges (X i) (J i) hρ (hX i)
  let y := fun j : Fin (n+1) => (attenuate L.P).comp (x j)
  let w := fun i : Fin n => (aux (X i) (J i)).comp (center (x i.castSucc) (x i.succ))
  refine le_trans ?_ (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (price i) hh.le)
  refine Flow.finite_phase h hh (form L ρ) ?_ (fun _ => form_pos L hρ)
    X (fun _ => by unfold X; infer_instance) (fun i => errorMap (X i) (J i))
    (fun i => innerMap (J i)) a b first second y w ?_ ?_ ?_ ?_
  · intro u v
    rw [form_apply,form_apply,real_inner_comm (L.S (restore L.P v)),real_inner_comm v]
  · simp [y,h0]
  · simp [y,h1]
  · intro i v
    exact ⟨left_mem _ _ v, right_mem _ _ v, Q_mem (X i) _⟩
  · intro v hv
    refine lt_of_le_of_lt (Finset.sum_le_sum fun i _ => ?_) (hneg v hv)
    exact compare_action (X i) hh hρ (J i) (left_mem _ _ v) (right_mem _ _ v) (hX i)

/-- Finite transfer for the sharp kinetic change in Lemma B3.1. -/
theorem sharp_phase : Grid.SharpPhase := by
  intro V H _ _ _ _ _ n L h hh J x h0 h1 hs hneg
  let f := fun ρ : ℝ => ∑ i, h * (Grid.sharpSpeed (J i) +
    ρ * Module.finrank ℝ (space L (x i.castSucc) (x i.succ)))
  have hc : Continuous f := by unfold f; fun_prop
  have he : π * Module.finrank ℝ V ≤ f 0 := by
    refine ge_of_tendsto (hc.continuousWithinAt (x := 0) (s := Ioi 0)) ?_
    filter_upwards [self_mem_nhdsWithin] with ρ hρ
    exact regularized_price hh hρ J x h0 h1 hs hneg
  simpa [f] using he

end Stacks.Kinetic
