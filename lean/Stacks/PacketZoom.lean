-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.Resize
public import Stacks.WaveMass
public import Stacks.PolytopeGeometry

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum
open scoped RealInnerProductSpace
namespace Stacks.Polytope.Body
variable {d M : ℕ} (P : Body d M) (a : Euc d) {r k : ℝ}

theorem zoom_iff (hr : 0 < r) (x : Euc d) :
    (∀ i, ⟪P.normal i,x⟫ < P.gap i a / r) ↔ a + r • x ∈ P.region := by
  apply forall_congr'
  intro i
  rw [lt_div_iff₀ hr,Body.gap,inner_add_right,real_inner_smul_right,mul_comm]
  constructor <;> intro h <;> linarith

/-- Local coordinates in a disjoint ball, retaining the original facet labels. -/
def zoom (hr : 0 < r) : Body d M where
  n := P.n
  npos := P.npos
  bound := P.bound
  normal := P.normal
  unit := P.unit
  offset i := P.gap i a / r
  inside := by
    obtain ⟨x,hx⟩ := P.nonempty
    refine ⟨r⁻¹ • (x-a),(P.zoom_iff a hr _).mpr ?_⟩
    rwa [smul_inv_smul₀ hr.ne',add_sub_cancel]
  bounded := by
    obtain ⟨C,hC⟩ := P.bounded.subset_closedBall a
    refine (Metric.isBounded_closedBall (x := (0 : Euc d)) (r := C / r)).subset ?_
    intro x hx
    have h := Metric.mem_closedBall.mp (hC ((P.zoom_iff a hr x).mp hx))
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hr.le] at h
    rw [Metric.mem_closedBall,dist_zero_right,le_div_iff₀ hr,mul_comm]
    exact h

theorem zoom_region (hr : 0 < r) :
    (P.zoom a hr).region = {x | a + r • x ∈ P.region} :=
  Set.ext (P.zoom_iff a hr)

theorem zoom_gap (hr : 0 < r) (i : Fin P.n) (x : Euc d) :
    (P.zoom a hr).gap i x = P.gap i (a + r • x) / r := by
  change P.gap i a / r - ⟪P.normal i,x⟫ = _
  rw [gap,gap,inner_add_right,real_inner_smul_right]
  field_simp
  ring

theorem zoom_spec (hr : 0 < r) (S : Patch.Spectrum P.region k) :
    ∃ T : Patch.Spectrum (P.zoom a hr).region (k*r), ∀ v : Euc d → ℝ,
      T.frequencies (fun x => v (a + r • x)) 1 = S.frequencies v r := by
  rw [P.zoom_region]
  obtain ⟨T,he,hφ⟩ := S.resize_full a hr
  refine ⟨T,fun v => ?_⟩
  have ha (j) : T.atom (fun x => v (a + r • x)) j = S.atom v j := by
    unfold Patch.Spectrum.atom
    rw [← Patch.Spectrum.resize_integral a hr (fun x => v x ^ 2 * S.φ j x ^ 2),
      ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    dsimp only
    rw [hφ,mul_pow,Real.sq_sqrt (pow_pos hr d).le]
    ring
  apply congrArg Measure.sum
  funext j
  simp only [Patch.Spectrum.pair,ha,he,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hr.le,one_mul]

end Stacks.Polytope.Body
