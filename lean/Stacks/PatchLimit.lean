-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PatchSard

@[expose] public noncomputable section

open Drum Set Metric MeasureTheory Filter Topology

namespace Stacks.Stretch

open Bounded
variable {d : ℕ} {x : ℕ → Test d} {U : Domain d} {T : Op d}

/-- Normalized inverse stretches. Compactness here avoids choosing output axes. -/
def Test.reverseMap (a : Test d) : Op d := a.short • a.A.symm.toContinuousLinearMap

theorem Test.reverse_cancel (a : Test d) (v : Euc d) :
    a.reverseMap (normalized a v) = v := by
  change a.short • (a.A.symm (a.short⁻¹ • a.A v)) = v
  rw [map_smul, a.A.symm_apply_apply,smul_inv_smul₀ a.short_pos.ne']

theorem Test.reverse_norm (a : Test d) : ‖a.reverseMap‖ = 1 := by
  have hp := a.short_pos
  have hd := a.hd
  apply le_antisymm
  · rw [reverseMap,norm_smul,Real.norm_of_nonneg hp.le]
    exact (mul_le_mul_of_nonneg_left a.inverse_bound hp.le).trans_eq (mul_inv_cancel₀ hp.ne')
  obtain ⟨v,hv,_,hu⟩ := common_vector (normalized a) (normalized a) ⟨d-1,by omega⟩
  rw [last_normalized,one_mul] at hu
  have h := a.reverseMap.le_opNorm (normalized a v)
  rw [a.reverse_cancel] at h
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hv)
  rw [one_mul]
  exact h.trans (mul_le_mul_of_nonneg_left hu (norm_nonneg _))

theorem Test.reverse_min (a : Test d) :
    sv a.reverseMap ⟨d-1,by have := a.hd; omega⟩ * a.ratio 1 ≤ 1 := by
  have hd := a.hd
  obtain ⟨v,hv,hu,_⟩ := common_vector (normalized a) (normalized a)
    ⟨1-1,by omega⟩
  rw [sv_normalized a (show 1 ≤ d by omega)] at hu
  have h := lower_on_head a.reverseMap ⟨d-1,by omega⟩ (normalized a v)
    (by intro j hj; change d-1 < j.val at hj; omega)
  rw [a.reverse_cancel] at h
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hv)
  rw [mul_assoc,one_mul]
  exact (mul_le_mul_of_nonneg_left hu (sv_nonneg _ _)).trans h

theorem reverse_limit (x : ℕ → Test d) :
    ∃ (φ : ℕ → ℕ) (T : Op d), StrictMono φ ∧
      Tendsto (fun j => (x (φ j)).reverseMap) atTop (𝓝 T) := by
  obtain ⟨T,_,φ,hφ,hT⟩ := (isCompact_closedBall (0 : Op d) 1).tendsto_subseq
    (x := fun j => (x j).reverseMap) (fun j => by simp [mem_closedBall,(x j).reverse_norm])
  exact ⟨φ,T,hφ,hT⟩

theorem reverse_unit (ht : Tendsto (fun j => (x j).reverseMap) atTop (𝓝 T)) : ‖T‖ = 1 := by
  exact tendsto_nhds_unique ht.norm
    (tendsto_const_nhds.congr' (Eventually.of_forall fun j => (x j).reverse_norm.symm))

theorem singular (ht : Tendsto (fun j => (x j).reverseMap) atTop (𝓝 T))
    (hl : Tendsto (fun j => (x j).ratio 1) atTop atTop) :
    ¬ Function.Injective T := by
  intro hi
  have hd := (x 0).hd
  let i : Fin d := ⟨d-1,by omega⟩
  have hs : 0 < sv T i := by
    apply T.toLinearMap.injective_iff_forall_lt_finrank_singularValues_pos.mp hi
    rw [finrank_euclideanSpace_fin]
    exact i.isLt
  have h := ((continuous_sv i).tendsto _).comp ht
  obtain ⟨j,hj,hk⟩ := ((h.eventually_const_lt (half_lt_self hs)).and
    (hl.eventually_gt_atTop (1/(sv T i/2)))).exists
  have hp := (div_lt_iff₀ (half_pos hs)).mp hk
  rw [mul_comm] at hp
  exact (hp.trans_le (mul_le_mul_of_nonneg_right hj.le (zero_le_one.trans
    ((x j).ratio_ge (by omega))))).not_ge (x j).reverse_min

/-- The limiting affine model of a chart whose reference point in the
original domain tends to a. -/
def window (T : Op d) (a : Euc d) (U : Domain d) := {u | a + T u ∈ U}

theorem window_open (hu : IsOpen U) (T : Op d) (a : Euc d) : IsOpen (window T a U) :=
  hu.preimage (continuous_const.add T.continuous)

theorem window_cylinder {v : Euc d} (hv : T v = 0) (a : Euc d) (s : ℝ) (u : Euc d) :
    u + s • v ∈ window T a U ↔ u ∈ window T a U := by
  simp [window,hv]

theorem window_ellipsoid (T : Op d) (a u : Euc d) :
    u ∈ window T a (ball d) ↔ ‖a + T u‖ < 1 := by
  simp [window,ball,Metric.mem_ball]

end Stacks.Stretch
