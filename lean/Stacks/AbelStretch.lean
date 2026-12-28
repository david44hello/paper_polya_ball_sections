-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.StretchProfiles

@[expose] public section

noncomputable section
namespace Stacks.Abel

open MeasureTheory Filter Set Topology
open scoped ENNReal

open Drum Stretch
open scoped RealInnerProductSpace

variable {d : ℕ} {F : Frame d} {L : ℝ} {V : Stretch.Domain d}

/-- The transverse coordinates have no finite stretches in this splitting. -/
def Orthogonal (F : Frame d) : Prop := ∀ i, F.B i = 1

theorem Orthogonal.norm_sq (h : Orthogonal F) (x : Euc F.m) (y : Euc F.p) :
    ‖F.chart (x,y)‖^2 = ‖x‖^2 + ‖y‖^2 := by
  rw [F.metric, EuclideanSpace.norm_sq_eq x]
  unfold Orthogonal at h
  simp only [h, div_one, Real.norm_eq_abs, sq_abs]

def Orthogonal.isometry (h : Orthogonal F) :
    WithLp 2 (Euc F.m × Euc F.p) ≃ₗᵢ[ℝ] Euc d where
  toLinearEquiv := ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).trans F.chart).toLinearEquiv
  norm_map' z := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
    exact h.norm_sq z.fst z.snd

theorem Orthogonal.inner (h : Orthogonal F) (x u : Euc F.m) (y v : Euc F.p) :
    ⟪F.chart (x,y), F.chart (u,v)⟫ = ⟪x,u⟫ + ⟪y,v⟫ := by
  have e := h.isometry.inner_map_map (WithLp.toLp 2 (x,y)) (WithLp.toLp 2 (u,v))
  rw [WithLp.prod_inner_apply] at e
  exact e

theorem Orthogonal.preserving (h : Orthogonal F) : MeasurePreserving F.chart :=
  h.isometry.measurePreserving.comp (WithLp.volume_preserving_toLp _ _)

theorem Orthogonal.size (h : Orthogonal F) (hV : IsBoundedPosOpen V) : F.size V = vol V :=
  congrArg ENNReal.toReal (h.preserving.measure_preimage hV.1.measurableSet.nullMeasurableSet)

/-- The fixed map in the given coordinates, for any real scale. -/
def stretch (F : Frame d) (L : ℝ) (z : Euc d) :=
  F.chart ((F.chart.symm z).1, L • (F.chart.symm z).2)

def axialEquiv (p : ℕ) (hL : 0 < L) : Euc p ≃L[ℝ] Euc p where
  toFun x := L • x
  invFun x := L⁻¹ • x
  left_inv x := inv_smul_smul₀ hL.ne' x
  right_inv x := smul_inv_smul₀ hL.ne' x
  map_add' := smul_add L
  map_smul' c x := smul_comm L c x
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def linear (F : Frame d) (hL : 0 < L) : Stretch.Map d :=
  (F.chart.symm.trans ((ContinuousLinearEquiv.refl ℝ _).prodCongr
    (axialEquiv F.p hL))).trans F.chart

theorem linear_eq (F : Frame d) (hL : 0 < L) : ⇑(linear F hL) = stretch F L := rfl

theorem stretch_chart (F : Frame d) (L : ℝ) (x : Euc F.m) (y : Euc F.p) :
    stretch F L (F.chart (x,y)) = F.chart (x,L • y) := by
  simp [stretch]

theorem stretch_fiber (F : Frame d) (V : Stretch.Domain d) (hL : 0 < L) (y : Euc F.p) :
    F.fiber (stretch F L '' V) y = F.fiber V (L⁻¹ • y) := by
  ext x
  change F.chart (x,y) ∈ (linear F hL) '' V ↔ F.chart (x,L⁻¹ • y) ∈ V
  rw [← show linear F hL (F.chart (x,L⁻¹ • y)) = F.chart (x,y) by
    rw [linear_eq, stretch_chart, smul_inv_smul₀ hL.ne']]
  exact (linear F hL).injective.mem_set_image

theorem Orthogonal.volume_stretch (h : Orthogonal F) (hp : F.p = 1) (hV : IsBoundedPosOpen V)
    (hL : 0 < L) (hD : IsBoundedPosOpen (stretch F L '' V)) :
    vol (stretch F L '' V) = L * F.size V := by
  rw [← h.size hD, ← (F.volumes hD).2, ← (F.volumes hV).2]
  simp_rw [stretch_fiber F V hL]
  simpa only [finrank_euclideanSpace_fin, hp, pow_one, abs_of_pos hL, smul_eq_mul] using
    Measure.integral_comp_inv_smul volume (fun y => vol (F.fiber V y)) L

/-- A nonnegative diagonal entry realized in an orthogonal splitting
occurs among the singular values. -/
theorem singular_of_mode (A : Stretch.Map d) {u : Euc d} {s : ℝ} (hs : 0 ≤ s)
    (hu : u ≠ 0) (he : ∀ z, ⟪A u, A z⟫ = s^2 * ⟪u,z⟫) :
    ∃ i : Fin d, A.toLinearEquiv.toLinearMap.singularValues i = s := by
  let T := A.toLinearEquiv.toLinearMap
  have hev : Module.End.HasEigenvalue ((LinearMap.adjoint T).comp T) (s^2) := by
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := u)
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, hu⟩
    apply ext_inner_right ℝ
    intro z
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left, real_inner_smul_left]
    exact he z
  have hd : Module.finrank ℝ (Euc d) = d := finrank_euclideanSpace_fin
  obtain ⟨i, hi⟩ := T.isSymmetric_adjoint_comp_self.exists_eigenvalues_eq hd hev
  change T.isSymmetric_adjoint_comp_self.eigenvalues hd i = s^2 at hi
  refine ⟨i, ?_⟩
  rw [LinearMap.singularValues_fin _ hd, hi, Real.sqrt_sq hs]

theorem exists_nonzero (n : ℕ) (hn : 0 < n) : ∃ x : Euc n, x ≠ 0 := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  exact exists_ne 0

theorem Orthogonal.axes (h : Orthogonal F) (hL : 0 < L) :
    axis (linear F hL) d ≤ 1 ∧ L ≤ axis (linear F hL) 1 := by
  have hd := F.dim
  have hm := F.hm
  have hp := F.hp
  obtain ⟨x, hx⟩ := exists_nonzero F.m hm
  obtain ⟨y, hy⟩ := exists_nonzero F.p hp
  have hx' : F.chart (x,0) ≠ 0 := by simp [hx]
  have hy' : F.chart (0,y) ≠ 0 := by simp [hy]
  constructor
  · obtain ⟨i, hi⟩ := singular_of_mode (linear F hL) zero_le_one hx' (by
      intro z
      obtain ⟨⟨u,v⟩, rfl⟩ := F.chart.surjective z
      rw [linear_eq, stretch_chart, stretch_chart, h.inner, h.inner]
      simp)
    exact le_trans ((linear F hL).toLinearEquiv.toLinearMap.singularValues_antitone
      (show i.val ≤ d-1 by omega)) hi.le
  · obtain ⟨i, hi⟩ := singular_of_mode (linear F hL) hL.le hy' (by
      intro z
      obtain ⟨⟨u,v⟩, rfl⟩ := F.chart.surjective z
      rw [linear_eq, stretch_chart, stretch_chart, h.inner, h.inner]
      simp [real_inner_smul_left, real_inner_smul_right, sq, mul_assoc])
    exact hi.ge.trans ((linear F hL).toLinearEquiv.toLinearMap.singularValues_antitone
      (Nat.zero_le i.val))

theorem Orthogonal.expands (h : Orthogonal F) (hL : 1 ≤ L) (z : Euc d) :
    ‖z‖ ≤ ‖stretch F L z‖ := by
  obtain ⟨⟨u,v⟩, rfl⟩ := F.chart.surjective z
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), stretch_chart, h.norm_sq, h.norm_sq,
    norm_smul, Real.norm_of_nonneg (zero_le_one.trans hL)]
  exact add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _)
    (le_mul_of_one_le_left (norm_nonneg _) hL) 2)

theorem Orthogonal.short (h : Orthogonal F) (hL : 0 < L) (h₁ : 1 ≤ L) :
    axis (linear F hL) d = 1 := by
  let T := (linear F hL).toLinearEquiv.toLinearMap
  apply le_antisymm (h.axes hL).1
  have hd : 0 < d := by have := F.hm; have := F.dim; omega
  have hn : d - 1 < Module.finrank ℝ (Euc d) := by rw [finrank_euclideanSpace_fin]; omega
  obtain ⟨u, hu⟩ := (T.hasEigenvalue_adjoint_comp_self_sq_singularValues hn).exists_hasEigenvector
  have he : LinearMap.adjoint T (T u) = (axis (linear F hL) d)^2 • u := hu.apply_eq_smul
  have hs := LinearMap.adjoint_inner_left T u (T u)
  rw [he, real_inner_smul_left, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    ← mul_pow] at hs
  have ha := axis_pos hd le_rfl (linear F hL)
  have ht := (sq_eq_sq₀ (by positivity) (norm_nonneg _)).mp hs
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hu.2)
  rw [one_mul, ht]
  exact h.expands h₁ u

end Stacks.Abel
end
