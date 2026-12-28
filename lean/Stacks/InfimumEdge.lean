-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.InfimumArea

@[expose] public section

noncomputable section
namespace Stacks.Infimum

open Drum MeasureTheory Filter Set Topology Stacks.Stretch
open scoped ENNReal ContDiff
open Classical

open scoped RealInnerProductSpace

/-!
## Geometric endpoint for a prescribed scalar stretch

The inverse transpose acts on the normal by the reciprocal finite
stretches and zero in each long direction. The slab estimate gives
a uniform positive lower bound for the resulting edge.
-/

variable {d : ℕ} {U : Set (Euc d)} {f : Euc d → ℝ} {F G : Frame d}

/-- Unit vectors of the finite block in the original coordinates. -/
def direction (F : Frame d) (i : Fin F.m) :=
  F.chart (EuclideanSpace.single i (F.B i), 0)

theorem weight_pos (F : Frame d) (i : Fin F.m) : 0 < F.B i :=
  lt_of_lt_of_le (by rw [F.first]; exact zero_lt_one : 0 < F.B ⟨0, F.hm⟩)
    (F.sorted (Fin.mk_le_mk.mpr (Nat.zero_le _)))

theorem direction_unit (F : Frame d) (i : Fin F.m) : ‖direction F i‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [direction, F.metric, Finset.sum_eq_single i]
  · simp [(weight_pos F i).ne']
  · intro j _ h
    simp [EuclideanSpace.single, h]
  · simp

/-- Coordinate form of the projected normal appearing in the edge integral.
All longitudinal entries drop out. -/
theorem projected_norm (F : Frame d) (v : Euc d) :
    ‖ContinuousLinearMap.adjoint (shortBlock F) v‖ ^ 2 =
      ∑ i, (⟪v, direction F i⟫ / F.B i)^2 := by
  let e := order F.dim
  let u := ContinuousLinearMap.adjoint (shortBlock F) v
  have he (j : Fin d) : u j = ⟪v, shortBlock F (EuclideanSpace.single j 1)⟫ := by
    rw [← ContinuousLinearMap.adjoint_inner_left]
    simp [u, EuclideanSpace.inner_single_right]
  have hl (i : Fin F.m) : u (e.symm (.inl i)) = ⟪v, direction F i⟫ / F.B i := by
    have h : (coords F.dim (EuclideanSpace.single (e.symm (.inl i)) 1)).1 =
        EuclideanSpace.single i 1 := by
      ext j
      change EuclideanSpace.single (e.symm (.inl i)) (1 : ℝ) (e.symm (.inl j)) = _
      simp [EuclideanSpace.single, PiLp.single_apply]
    rw [he, eq_div_iff (weight_pos F i).ne', mul_comm, ← real_inner_smul_right]
    change ⟪v, F.B i • F.chart
      ((coords F.dim (EuclideanSpace.single (e.symm (.inl i)) 1)).1, 0)⟫ = _
    rw [h, ← map_smul]
    have heq : F.B i • EuclideanSpace.single i 1 = EuclideanSpace.single i (F.B i) := by
      ext j
      by_cases hj : j = i <;> simp [EuclideanSpace.single, hj]
    simp [direction, heq]
  have hr (i : Fin F.p) : u (e.symm (.inr i)) = 0 := by
    have h : (coords F.dim (EuclideanSpace.single (e.symm (.inr i)) 1)).1 = 0 := by
      ext j
      change EuclideanSpace.single (e.symm (.inr i)) (1 : ℝ) (e.symm (.inl j)) = 0
      simp [EuclideanSpace.single]
    rw [he]
    change ⟪v, F.chart ((coords F.dim (EuclideanSpace.single (e.symm (.inr i)) 1)).1, 0)⟫ = _
    rw [h, show ((0:Euc F.m), (0:Euc F.p)) = 0 from rfl, map_zero, inner_zero_right]
  change ‖u‖ ^ 2 = _
  rw [EuclideanSpace.real_norm_sq_eq, ← e.symm.sum_comp (fun i => u i ^ 2),
    Fintype.sum_sum_type]
  simp [hl, hr]

def SameAxes (F G : Frame d) : Prop :=
  G.p = F.p ∧ ∀ (i : Fin F.m) (j : Fin G.m), i.val = j.val → F.B i = G.B j

def scale (n : ℕ) := (n : ℝ) + 1

theorem scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity

theorem scale_limit : Tendsto scale atTop atTop :=
  tendsto_atTop_mono (fun _ => (lt_add_one _).le) tendsto_natCast_atTop_atTop

def ray (F : Frame d) (hu : IsBoundedPosOpen U) {k : ℝ} (hk : 0 < k) (n : ℕ) :=
  scalar F hu hk (scale n) (scale_pos n)

theorem ray_limit (F : Frame d) (hu : Smooth U) {k : ℝ} (hk : 0 < k) :
    Limit (ray F hu.1 hk) U :=
  ⟨hu, fun _ => hu, fun n => Eventually.of_forall fun _ => hu.near_self n⟩

theorem ray_large (F : Frame d) : ∀ᶠ n in atTop, ∀ i, F.B i ≤ scale n :=
  eventually_all.mpr fun i => tendsto_atTop.mp scale_limit (F.B i)

theorem ray_finite (F : Frame d) (hu : IsBoundedPosOpen U) {k : ℝ} (hk : 0 < k) (i : Fin F.m) :
    Tendsto (fun n => (ray F hu hk n).ratio (d - i.val)) atTop (𝓝 (F.B i)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [ray_large F] with n hn
  rw [Test.ratio, ray, scalar_short _ _ _ _ hn, div_one]
  exact (finite_axis F (scale_pos n) hn i).symm

theorem ray_split (F : Frame d) (hu : IsBoundedPosOpen U) {k : ℝ} (hk : 0 < k) :
    Split (ray F hu hk) F.p := by
  have := F.dim
  have := F.hm
  refine ⟨F.hp, by omega, ?_, ?_⟩
  · intro i hi hj
    refine scale_limit.congr' ?_
    filter_upwards [ray_large F] with n hn
    exact (scalar_ratio hu hk hi hj (scale_pos n) hn).symm
  intro i hi hj
  let j : Fin F.m := ⟨d-i, by omega⟩
  have he : d-j.val = i := by dsimp [j]; omega
  exact ⟨F.B j, F.first ▸ F.sorted (show (⟨0, F.hm⟩ : Fin F.m) ≤ j from Nat.zero_le _),
    by simpa only [he] using ray_finite F hu hk j⟩

theorem fits_ray {hu : IsBoundedPosOpen U} {k : ℝ} {hk : 0 < k}
    (h : Fits (ray F hu hk) F.p G) : SameAxes F G := by
  refine ⟨h.1, fun i j he => ?_⟩
  have ht := ray_finite F hu hk i
  rw [he] at ht
  exact tendsto_nhds_unique ht (h.2 j)

/-- Uniform positivity of the edge over all finite stretches in a fixed ball. -/
theorem edge_floor (ar : LinearArea d) (hu : Smooth U) (hf : Defines U f)
    {R : ℝ} (hr : 0 < R) (hR : U ⊆ Metric.ball 0 R) (F : Frame d) :
    c (d - 1)/4 * (1/R) ≤ edge F U f := by
  apply ge_of_tendsto (edge_limit ar F hu hf scale_pos (fun _ => one_pos) scale_limit)
  apply Eventually.of_forall
  intro j
  let x := ray F hu.1 one_pos j
  have := c_pos (d - 1)
  change _ ≤ x.boundaryCoeff
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [div_le_div_iff₀ hr (vol_pos x.domain), one_mul, mul_comm _ R]
  exact (Slabs.slab x.hd).area x R hu hr hR

/-- The scalar high-frequency limit with arbitrary relative rates. -/
theorem scalar_high (tr : LocalPatches d) (ar : LinearArea d)
    (hu : Smooth U) (hf : Defines U f) (F : Frame d)
    {r k : ℕ → ℝ} (hr : ∀ j, 0 < r j) (hk : ∀ j, 0 < k j)
    (ht : Tendsto r atTop atTop) (hkt : Tendsto k atTop atTop) :
    Tendsto (fun j => (scalar F hu.1 (hk j) (r j) (hr j)).deficit) atTop (𝓝 (edge F U f)) := by
  apply high_limit tr ⟨hu, fun _ => hu, fun n => Eventually.of_forall fun _ => hu.near_self n⟩
    F.hp _ _ (edge_limit ar F hu hf hr hk ht)
  · refine ht.congr' ?_
    filter_upwards [eventually_all.mpr fun i => tendsto_atTop.mp ht (F.B i)] with j hj
    exact (scalar_ratio hu.1 (hk j) F.hp le_rfl (hr j) hj).symm
  · refine hkt.congr' ?_
    filter_upwards [eventually_all.mpr fun i => tendsto_atTop.mp ht (F.B i)] with j hj
    rw [Test.freq, scalar_short _ _ _ _ hj, one_mul]
    rfl

/-- The edge for the prescribed orientation is approached by profiles
with precisely its finite singular values and number of long directions. -/
theorem edge_diagonal (tr : LocalPatches d) (box : SplitBoxes d) (ar : LinearArea d)
    (hu : Smooth U) (hf : Defines U f) (F : Frame d)
    {k : ℕ → ℝ} (hk : ∀ j, 0 < k j) (hkt : Tendsto k atTop atTop) :
    ∃ G : ℕ → Frame d, (∀ n, SameAxes F (G n)) ∧
      Tendsto (fun j => (G j).profile U (k j)) atTop (𝓝 (edge F U f)) := by
  obtain ⟨G, hg, h⟩ := split_diagonal tr box (ray_limit F hu one_pos) (ray_split F hu.1 one_pos)
    (edge_limit ar F hu hf scale_pos (fun _ => one_pos) scale_limit) hk hkt
  exact ⟨G, fun n => fits_ray (hg n).1, h⟩

end Stacks.Infimum
end
