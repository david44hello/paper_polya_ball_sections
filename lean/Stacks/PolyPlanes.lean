-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PolyPosition

@[expose] public noncomputable section

open Drum Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace Stacks.Polytope

abbrev Planes (d M : ℕ) := Fin M → Euc d

variable {d M : ℕ} {P : Body d M} {R k : ℝ}

def cell (W : Planes d M) : Set (Euc d) := {x | ∀ i, ⟪W i,x⟫ < 1}

theorem cell_open (W : Planes d M) : IsOpen (cell W) := by
  simp only [cell,ofPred_forall]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt (continuous_const.inner continuous_id) continuous_const

theorem cell_convex (W : Planes d M) : Convex ℝ (cell W) := by
  intro x hx y hy a b ha hb hab i
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
  rcases ha.eq_or_lt with h | h
  · rw [← h,zero_mul,zero_add,show b = 1 by linarith,one_mul]
    exact hy i
  linarith [mul_lt_mul_of_pos_left (hx i) h,mul_le_mul_of_nonneg_left (hy i).le hb]

theorem cell_ball {W : Planes d M} (hW : ‖W‖ ≤ 1) : Stretch.ball d ⊆ cell W := by
  intro z hz i
  have hw := (pi_norm_le_iff_of_nonneg zero_le_one).mp hW i
  have hl : ‖z‖ < 1 := by simpa [Stretch.ball,Metric.mem_ball] using hz
  exact (le_abs_self _).trans_lt ((abs_real_inner_le_norm _ _).trans_lt
    ((mul_le_of_le_one_left (norm_nonneg z) hw).trans_lt hl))

theorem cell_closure (W : Planes d M) (x : Euc d) :
    x ∈ closure (cell W) ↔ ∀ i, ⟪W i,x⟫ ≤ 1 := by
  constructor
  · intro hx i
    exact closure_minimal (s := cell W) (t := {z | ⟪W i,z⟫ ≤ 1})
      (fun z hz => (hz i).le) (isClosed_le (continuous_const.inner continuous_id) continuous_const) hx
  intro hx
  have ht : Tendsto (fun r : ℝ => r • x) (𝓝[<] 1) (𝓝 x) := by
    have h : Continuous (fun r : ℝ => r • x) := continuous_id.smul continuous_const
    simpa using (h.continuousWithinAt (x := (1:ℝ)) (s := Iio 1)).tendsto
  refine mem_closure_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr i
  rw [real_inner_smul_right]
  exact (mul_le_of_le_one_right hr.1.le (hx i)).trans_lt hr.2

namespace Position
variable (H : Position P k R)

def label (j : Fin M) : Fin P.n :=
  if h : j.val < P.n then ⟨j.val,h⟩ else ⟨0,P.npos⟩

theorem all_labels (i : Fin P.n) : ∃ j : Fin M, label (P := P) j = i := by
  refine ⟨⟨i.val,i.isLt.trans_le P.bound⟩,?_⟩
  simp [label,i.isLt]

theorem gap_pos (i : Fin P.n) : 0 < P.gap i H.z := by
  have hz := (H.point 0).mpr H.zero
  rw [map_zero,zero_add] at hz
  exact P.mem_region.mp hz i

def normal (i : Fin P.n) :=
  (P.gap i H.z)⁻¹ • LinearMap.adjoint H.x.A.toLinearEquiv.toLinearMap (P.normal i)

theorem test (i : Fin P.n) (v : Euc d) :
    ⟪H.normal i,v⟫ < 1 ↔ ⟪P.normal i,H.x.A v + H.z⟫ < P.offset i := by
  rw [normal,real_inner_smul_left,LinearMap.adjoint_inner_left,inv_mul_lt_iff₀ (H.gap_pos i),
    mul_one,Body.gap,inner_add_right]
  exact lt_sub_iff_add_lt

theorem norm_bound (i : Fin P.n) : ‖H.normal i‖ ≤ 1 := by
  by_contra! ht
  have hp := zero_lt_one.trans ht
  let u := (‖H.normal i‖^2)⁻¹ • H.normal i
  have hu : u ∈ Stretch.ball d := by
    rw [Stretch.ball, Metric.mem_ball,dist_zero_right]
    unfold u
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_lt_iff₀ (by positivity),mul_one]
    nlinarith
  have hh := (H.test i u).mpr ((H.point u).mpr (H.inside hu) i)
  unfold u at hh
  rw [real_inner_smul_right,real_inner_self_eq_norm_sq,inv_mul_cancel₀ (sq_pos_of_pos hp).ne'] at hh
  exact lt_irrefl _ hh

def walls : Planes d M := fun j => H.normal (label (P := P) j)

theorem walls_bound : ‖H.walls‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ => H.norm_bound _

theorem walls_eq : H.x.U = cell H.walls := by
  ext v
  rw [← H.point]
  constructor
  · intro h j
    exact (H.test _ v).mpr (h _)
  intro h i
  obtain ⟨j,rfl⟩ := all_labels i
  exact (H.test _ v).mp (h j)

end Position
end Stacks.Polytope
