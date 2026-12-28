-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.StretchUniform
public import Stacks.PolytopeSlab
public import Drum.Proofs.Spectrum

@[expose] public section

noncomputable section
namespace Stacks.Slabs

open Drum MeasureTheory Filter Set Topology Stacks.Stretch
open scoped ContDiff ENNReal RealInnerProductSpace

variable {d : ℕ}

/-- The normalized image of a last right singular vector is a left singular
direction. In particular, this uses the last *nonzero* singular value. -/
theorem shortest (a : Test d) :
    ∃ e : Euc d, ‖e‖ = 1 ∧ ∀ x, |⟪e, a.A x⟫| ≤ a.short * ‖x‖ := by
  let T := a.A.toLinearEquiv.toLinearMap
  have hn : d - 1 < Module.finrank ℝ (Euc d) := by
    rw [finrank_euclideanSpace_fin]
    have := a.hd
    omega
  obtain ⟨u, hu⟩ :=
    (T.hasEigenvalue_adjoint_comp_self_sq_singularValues hn).exists_hasEigenvector
  have he : LinearMap.adjoint T (T u) = a.short ^ 2 • u := hu.apply_eq_smul
  have hs := a.short_pos
  have ht : ‖T u‖ = a.short * ‖u‖ := by
    have h := LinearMap.adjoint_inner_left T u (T u)
    rw [he, real_inner_smul_left, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      ← mul_pow] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp h.symm
  have hp : 0 < ‖u‖ := norm_pos_iff.mpr hu.2
  have htu : 0 < ‖T u‖ := ht.symm ▸ mul_pos hs hp
  refine ⟨‖T u‖⁻¹ • T u, ?_, fun x => ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ htu.ne']
  change |⟪‖T u‖⁻¹ • T u, T x⟫| ≤ _
  rw [real_inner_smul_left, ← T.adjoint_inner_left, he, real_inner_smul_left,
    abs_mul, abs_mul, abs_of_pos (inv_pos.mpr htu), abs_of_nonneg (sq_nonneg _),
    inv_mul_le_iff₀ htu, ht]
  exact (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm u x) (sq_nonneg _)).trans_eq
    (by ring)

theorem enclosure (a : Test d) {R : ℝ} (hR : a.U ⊆ Metric.ball 0 R) :
    ∃ e : Euc d, ‖e‖ = 1 ∧ ∀ x ∈ a.D, |⟪e, x⟫| ≤ a.short * R := by
  obtain ⟨e, he, h⟩ := shortest a
  refine ⟨e, he, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact (h x).trans (mul_le_mul_of_nonneg_left
    (by simpa using (Metric.mem_ball.mp (hR hx)).le) a.short_pos.le)

open Polytope in
/-- Integration by parts against the signed coordinate in a centered slab.
The radius is the half-width, and the test functions are real-valued. -/
theorem poincare {D : Set (Euc d)} {e : Euc d} (he : ‖e‖ = 1) {W : ℝ}
    (hslab : ∀ x ∈ D, |⟪e, x⟫| ≤ W) {u : Euc d → ℝ} (hu : u ∈ testFunctions D) :
    mass u ≤ 4 * W^2 * energy u := by
  let f := innerSL ℝ e
  let g := fun x => u x ^ 2
  have hc : ContDiff ℝ ∞ g := hu.1.pow 2
  have hs : HasCompactSupport g :=
    hu.2.1.comp_left (g := fun y : ℝ => y ^ 2) (by norm_num)
  have hi : Integrable g := square_integrable hu.1.continuous hu.2.1
  have hder (x) : fderiv ℝ f x e = 1 := by
    rw [f.hasFDerivAt.fderiv]
    simp [f, he]
  have h₁ : Integrable (fun x => fderiv ℝ f x e * g x) := by
    simp only [hder, one_mul]
    exact hi
  have h₂ : Integrable (fun x => f x * fderiv ℝ g x e) :=
    (f.continuous.mul ((hc.continuous_fderiv (by simp)).clm_apply
      continuous_const)).integrable_of_hasCompactSupport (directional_compact hs e).mul_left
  have h₃ : Integrable (fun x => f x * g x) :=
    (f.continuous.mul hc.continuous).integrable_of_hasCompactSupport hs.mul_left
  have hint := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h₁ h₂ h₃
    (fun x _ => f.differentiableAt) (fun x _ => hc.differentiable (by simp) x)
  simp only [hder, one_mul] at hint
  have hm : (∫ x, -(f x * fderiv ℝ g x e)) ≤
      ∫ x, (1/2 : ℝ) * g x + (2*W^2) * gradSq u x := by
    refine integral_mono h₂.neg ((hi.const_mul _).add ((gradSq_integrable hu).const_mul _)) ?_
    intro x
    change -(f x * fderiv ℝ g x e) ≤ (1/2 : ℝ) * g x + 2 * W^2 * gradSq u x
    have hg := directional_sq_le u x e he
    unfold g
    rw [fderiv_fun_pow 2 (hu.1.differentiable (by simp) x)]
    change -(f x * (((2 : ℕ) • u x ^ (2 - 1 : ℕ)) • (fderiv ℝ u x e))) ≤ _
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    by_cases hx : u x = 0
    · simpa [hx] using mul_nonneg (show 0 ≤ 2 * W^2 by positivity) ((sq_nonneg _).trans hg)
    have hb : |f x| ≤ W := hslab x (hu.2.2 (subset_tsupport u hx))
    have hgap : f x ^ 2 ≤ W^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hb 2
    have hh := mul_le_mul hgap hg (sq_nonneg _) (sq_nonneg _)
    linarith [sq_nonneg (u x + 2 * f x * fderiv ℝ u x e)]
  rw [integral_neg, hint, neg_neg, integral_add (hi.const_mul _) ((gradSq_integrable hu).const_mul _),
    integral_const_mul, integral_const_mul] at hm
  change (∫ x, g x) ≤ 4 * W^2 * ∫ x, gradSq u x
  linarith

/-- The real variational infima are over nonempty sets of competitors. -/
theorem eigenvalue_floor (hd : 1 ≤ d) {D : Set (Euc d)} (hD : IsOpen D) (hne : D.Nonempty)
    {e : Euc d} (he : ‖e‖ = 1) {W : ℝ} (hw : 0 < W)
    (hslab : ∀ x ∈ D, |⟪e, x⟫| ≤ W) (j : ℕ) :
    1 / (4 * W^2) ≤ dirichletEig0 D j := by
  apply le_csInf (eigSet_nonempty hd hD hne j)
  rintro a ⟨V, hV, hj, ha⟩
  have : Module.Finite ℝ V := Module.finite_of_finrank_eq_succ hj
  have : Nontrivial V := (Module.finrank_pos_iff_of_free ℝ V).mp (by omega)
  obtain ⟨u, hu⟩ := exists_ne (0 : V)
  have hu' : (u : Euc d → ℝ) ≠ 0 := fun h => hu (Subtype.ext h)
  have hp := Polytope.mass_pos (hV u.property) hu'
  have hb := (poincare he hslab (hV u.property)).trans
    (mul_le_mul_of_nonneg_left (ha u u.property) (by positivity))
  rw [div_le_iff₀ (by positivity)]
  exact le_of_mul_le_mul_right (by linarith) hp

theorem low (a : Test d) (R : ℝ) (hr : 0 < R) (hR : a.U ⊆ Metric.ball 0 R)
    (hk : a.freq < 1 / (2 * R)) : count a.D a.k = 0 := by
  obtain ⟨e, he, hb⟩ := enclosure a hR
  have hp := a.short_pos
  have hne := nonempty_of_measure_ne_zero a.domain.2.2.ne'
  have hfloor := eigenvalue_floor (by have := a.hd; omega) a.domain.1 hne he (mul_pos hp hr) hb
  have hk' : a.k^2 < 1 / (4 * (a.short * R)^2) := by
    rw [lt_div_iff₀ (by positivity)]
    have hf := (lt_div_iff₀ (by positivity)).mp hk
    have h := (sq_lt_sq₀ (mul_nonneg a.freq_pos.le (by positivity)) zero_le_one).mpr hf
    unfold Test.freq at h
    linarith
  have hem : {i | dirichletEig0 a.D i ≤ a.k^2} = ∅ :=
    Set.eq_empty_of_forall_notMem fun i => (hk'.trans_le (hfloor i)).not_ge
  simp [count, dirichletCount, hem]

end Stacks.Slabs
end
