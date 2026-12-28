-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PolyBand
public import Stacks.EdgeTube

@[expose] public noncomputable section

open Drum Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace

namespace Stacks.Polytope
variable {d M : ℕ} {P : Body d M} {R k : ℝ} {W : Planes d M}

/-- Enlarge the edge set to entire pairwise intersections. This only
increases the discarded region, and the quadratic tube estimate still holds. -/
def crossings (W : Planes d M) :=
  {z | ∃ i j, W i ≠ W j ∧ ⟪W i,z⟫ = 1 ∧ ⟪W j,z⟫ = 1}

theorem positive_pairing (hb : Bornology.IsBounded (cell W)) {x : Euc d} (hx : x ≠ 0) :
    ∃ i, 0 < ⟪W i,x⟫ := by
  obtain ⟨r,hr,h⟩ := hb.subset_ball_lt 0 0
  have hp := norm_pos_iff.mpr hx
  by_contra! hn
  have hh : (r / ‖x‖) • x ∈ cell W := by
    intro i
    rw [real_inner_smul_right]
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (hn i)).trans_lt one_pos
  have hl := Metric.mem_ball.mp (h hh)
  rw [dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity),div_mul_cancel₀ _ hp.ne'] at hl
  exact lt_irrefl _ hl

theorem crossings_nonempty (hd : 2 ≤ d) (hb : Bornology.IsBounded (cell W)) :
    (crossings W).Nonempty := by
  let _ : Nonempty (Fin d) := ⟨⟨0,by omega⟩⟩
  obtain ⟨a,ha⟩ := exists_ne (0 : Euc d)
  obtain ⟨i,hi⟩ := positive_pairing hb ha
  let L := innerₗ (Euc d) (W i)
  have hn : ¬ Function.Injective L := by
    intro h
    have hf := LinearMap.finrank_le_finrank_of_injective h
    rw [finrank_euclideanSpace_fin,Module.finrank_self] at hf
    omega
  obtain ⟨x,y,hxy,hne⟩ := Function.not_injective_iff.mp hn
  let b := x-y
  have hz : ⟪W i,b⟫ = 0 := by change L (x-y) = 0; rw [map_sub,hxy,sub_self]
  obtain ⟨j,hj⟩ := positive_pairing hb (show b ≠ 0 from sub_ne_zero.mpr hne)
  let c := ⟪W i,a⟫⁻¹ • a
  refine ⟨c + ((1-⟪W j,c⟫) / ⟪W j,b⟫) • b,i,j,?_,?_,?_⟩
  · intro h
    rw [h] at hz
    exact hj.ne' hz
  · unfold c
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,hz,mul_zero,add_zero,
      inv_mul_cancel₀ hi.ne']
  · rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,div_mul_cancel₀ _ hj.ne']
    ring

namespace Position
variable (H : Position P k R)

def origin (v : Euc d) := H.x.A.symm (v - H.z)
def forward (u : Euc d) := H.x.A u + H.z
def back (v : Euc d) := H.x.short • H.origin v
def edges := (fun z => H.x.short • z) '' crossings H.walls
def box := H.forward '' Metric.ball (0 : Euc d) (2*R+1)

theorem returned (v : Euc d) : H.forward (H.origin v) = v := by
  simp [forward,origin]

theorem inverse (u : Euc d) : H.origin (H.forward u) = u := by
  simp [origin,forward]

theorem edges_nonempty : H.edges.Nonempty :=
  (crossings_nonempty H.x.hd (W := H.walls) (by rw [← H.walls_eq]; exact H.x.hU.2.1)).image _

theorem back_dist (u v : Euc d) :
    dist (H.back u) (H.back v) = H.x.short * dist (H.origin u) (H.origin v) := by
  rw [back,back,dist_eq_norm,← smul_sub,norm_smul,Real.norm_of_nonneg H.x.short_pos.le,
    dist_eq_norm]

theorem contraction : LipschitzWith 1 H.back := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  rw [H.back_dist,NNReal.coe_one,one_mul,origin,origin]
  refine (mul_le_mul_of_nonneg_left (H.x.inverse_dist _ _) H.x.short_pos.le).trans_eq ?_
  rw [dist_sub_right,mul_inv_cancel_left₀ H.x.short_pos.ne']

theorem origin_mem {u : Euc d} (hu : u ∈ P.region) : H.origin u ∈ H.x.U :=
  (H.point _).mp (by change H.forward (H.origin u) ∈ _; rwa [H.returned])

theorem origin_norm {u : Euc d} (hu : u ∈ closure P.region) : ‖H.origin u‖ ≤ R := by
  have hc : Continuous H.origin := H.x.A.symm.continuous.comp (continuous_id.sub continuous_const)
  have hb : P.region ⊆ {v | ‖H.origin v‖ ≤ R} := by
    intro v hv
    have ht := Metric.mem_ball.mp (H.outside (H.origin_mem hv))
    rw [dist_zero_right] at ht
    exact ht.le
  exact closure_minimal hb (isClosed_le hc.norm continuous_const) hu

theorem box_bdd : Bornology.IsBounded H.box := by
  have hc : Continuous H.forward := H.x.A.continuous.add continuous_const
  exact (Metric.isBounded_ball.isCompact_closure.image hc).isBounded.subset
    (image_mono subset_closure)

theorem image_volume (D : Set (Euc d)) : vol (H.forward '' D) = Boxes.jac H.x.A * vol D := by
  have he : H.forward '' D = translateSet (H.x.A '' D) H.z := by
    ext v
    change (∃ u ∈ D, H.x.A u + H.z = v) ↔ (∃ u ∈ D, H.x.A u = v-H.z)
    simp_rw [eq_sub_iff_add_eq]
  rw [he,vol_translateSet,Boxes.volume_map]

theorem tube_subset {t : ℝ} (ht : 0 < t) :
    {z ∈ H.box | Metric.infDist (H.back z) H.edges ≤ 2*t} ⊆ H.forward ''
      (Metric.ball 0 (2*R+1) ∩ Metric.thickening (3*t/H.x.short) (crossings H.walls)) := by
  rintro _ ⟨⟨v,hv,rfl⟩,hg⟩
  refine ⟨v,⟨hv,?_⟩,rfl⟩
  obtain ⟨_,⟨w,hw,rfl⟩,hd⟩ := (Metric.infDist_lt_iff H.edges_nonempty).mp
    (hg.trans_lt (by linarith : 2*t < 3*t))
  change dist (H.back (H.forward v)) (H.x.short • w) < 3*t at hd
  rw [back,H.inverse,dist_eq_norm,← smul_sub,norm_smul,Real.norm_of_nonneg H.x.short_pos.le,
    ← dist_eq_norm] at hd
  exact Metric.mem_thickening_iff.mpr ⟨w,hw,by rwa [lt_div_iff₀' H.x.short_pos]⟩

end Position
end Stacks.Polytope
