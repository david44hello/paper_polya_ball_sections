-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PolyFlat

@[expose] public noncomputable section
open Drum Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace Stacks.Polytope
variable {d M : ℕ} {P : Body d M} {k R : ℝ}

def shrinkFactor (R : ℝ) := 1 / (100 * (R + 1))

theorem factor_bounds (hr : 1 ≤ R) :
    0 < shrinkFactor R ∧ 20 * shrinkFactor R ≤ 1 ∧
    (2*R + 3) * (6 * shrinkFactor R) ≤ 1 ∧ 6 * shrinkFactor R * R ≤ 1/2 := by
  have := zero_lt_one.trans_le hr
  unfold shrinkFactor
  refine ⟨by positivity,?_,?_,?_⟩ <;> field_simp <;> linarith

namespace Position
variable (H : Position P k R)

def g := scale k P.inradius H.back H.edges
def radii (z : Euc d) := shrinkFactor R * H.g z

include H in
theorem k_pos : 0 < k := H.x.hk.trans_eq H.freq
theorem g_pos (z : Euc d) : 0 < H.g z :=
  (inv_pos.mpr H.k_pos).trans_le (le_max_left _ _)

theorem g_le (hk : k⁻¹ ≤ P.inradius) (z : Euc d) : H.g z ≤ P.inradius :=
  max_le hk (min_le_left _ _)

theorem slow : Patch.Slow (closure P.region) H.radii := by
  obtain ⟨hp,hl,_⟩ := factor_bounds H.large
  apply Patch.slow_of_lipschitz (L := 1) _ hp zero_le_one (by rwa [mul_one])
  intro a _ b _
  have h := (scale_lipschitz k P.inradius H.contraction H.edges).dist_le_mul a b
  rw [NNReal.coe_one,Real.dist_eq] at h
  exact h

theorem net : Nonempty (Patch.Net (closure P.region) H.radii) :=
  Patch.select P.bounded.isCompact_closure fun z _ => mul_pos (factor_bounds H.large).1 (H.g_pos z)

theorem contained (hk : k⁻¹ ≤ P.inradius) {u : Euc d} (hu : u ∈ closure P.region) :
    Metric.ball u (H.radii u) ⊆ H.box := by
  intro z hz
  have hs := H.x.short_pos
  have hl : shrinkFactor R ≤ 1 := by linarith [(factor_bounds H.large).2.1]
  have hm : H.radii u ≤ H.x.short * R :=
    (mul_le_of_le_one_left (H.g_pos u).le hl).trans ((H.g_le hk u).trans H.upper)
  have h := H.contraction.dist_le_mul z u
  rw [H.back_dist,NNReal.coe_one,one_mul] at h
  have ht := lt_of_mul_lt_mul_left (h.trans_lt ((Metric.mem_ball.mp hz).trans_le hm)) hs.le
  refine ⟨H.origin z,?_,H.returned z⟩
  rw [Metric.mem_ball,dist_zero_right]
  rw [dist_eq_norm] at ht
  linarith [norm_sub_norm_le (H.origin z) (H.origin u),H.origin_norm hu]

/-- A sixfold window leaves room around the fivefold cutoff support. -/
theorem free_or_flat {u : Euc d} (hu : u ∈ closure P.region) (h : k⁻¹ < H.g u) :
    ∃ i : Fin M, ∀ z ∈ Metric.ball u (6 * H.radii u),
      z ∈ P.region ↔ ⟪H.walls i,H.origin z⟫ < 1 := by
  have he : H.g u = min P.inradius (Metric.infDist (H.back u) H.edges) :=
    max_eq_right (lt_of_not_ge fun h' => h.not_ge (max_le le_rfl h')).le
  obtain ⟨hp,_,hl,hr⟩ := factor_bounds H.large
  have h₁ : H.g u ≤ H.x.short * R := (he.le.trans (min_le_left _ _)).trans H.upper
  apply H.flat hu
  · unfold radii
    calc
      _ ≤ 6 * (shrinkFactor R * (H.x.short * R)) := by gcongr
      _ = H.x.short * (6 * shrinkFactor R * R) := by ring
      _ ≤ H.x.short / 2 := (mul_le_mul_of_nonneg_left hr H.x.short_pos.le).trans_eq (by ring)
  unfold radii
  rw [← mul_assoc (6:ℝ),← mul_assoc]
  exact (mul_le_of_le_one_left (H.g_pos _).le hl).trans (he.le.trans (min_le_right _ _))

end Position
end Stacks.Polytope
