-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Stacks.PatchTrace
public import Drum.Analysis

@[expose] public noncomputable section

open Drum MeasureTheory Set Filter Topology
open Drum.Projection Drum.UpperTrial
open scoped RealInnerProductSpace

namespace Stacks.FreeWave

def lap {d : ℕ} (f : Euc d → ℝ) (x : Euc d) : ℝ := ∑ i : Fin d, pd i (pd i f) x

variable {d : ℕ} {U : Set (Euc d)}

private theorem pd_test {f : Euc d → ℝ} (hf : f ∈ testFunctions U) (i : Fin d) :
    pd i f ∈ testFunctions U :=
  ⟨(hf.1.fderiv_right (by simp)).clm_apply contDiff_const,
    hf.2.1.fderiv_apply ℝ _, (tsupport_fderiv_apply_subset ℝ _).trans hf.2.2⟩

private theorem lap_test {f : Euc d → ℝ} (hf : f ∈ testFunctions U) :
    lap f ∈ testFunctions U := by
  rw [show lap f = ∑ i, pd i (pd i f) by ext x; simp [lap]]
  exact (testFunctions U).sum_mem fun i _ => pd_test (pd_test hf i) i

private theorem mass_add (v w : testFunctions U) :
    mass (v + w : testFunctions U).val =
      mass v.val + 2 * l2Inner v.val w.val + mass w.val := by
  have hl : low (liftCore U (v + w)) = low (liftCore U v) + low (liftCore U w) := by
    rw [map_add]
    exact (lowL d).map_add _ _
  rw [← liftMass, hl, norm_add_sq_real, liftMass, liftMass,
    (Represents.core v).inner (Represents.core w)]

private theorem energy_sum (v : testFunctions U) :
    energy v.val = ∑ i, mass (pd i v.val) := by
  unfold energy gradSq mass
  exact integral_finsetSum _ fun i _ =>
    (Represents.core ⟨_, pd_test v.property i⟩).lp.integrable_sq

private theorem energy_add (v w : testFunctions U) :
    energy (v + w : testFunctions U).val = energy v.val +
      2 * (∑ i, l2Inner (pd i v.val) (pd i w.val)) + energy w.val := by
  have hpd (i : Fin d) : pd i (v + w : testFunctions U).val = pd i v.val + pd i w.val := by
    funext x
    change fderiv ℝ (v.val + w.val) x (EuclideanSpace.single i 1) = _
    rw [fderiv_add (v.property.1.differentiable (by simp) x)
      (w.property.1.differentiable (by simp) x)]
    rfl
  rw [energy_sum, energy_sum, energy_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hpd]
  exact mass_add ⟨_, pd_test v.property i⟩ ⟨_, pd_test w.property i⟩

private theorem test_mul {f g : Euc d → ℝ} (hf : f ∈ testFunctions U)
    (hg : g ∈ testFunctions U) : Integrable (fun x => f x * g x) :=
  (hf.1.continuous.mul hg.1.continuous).integrable_of_hasCompactSupport hg.2.1.mul_left

private theorem parts (v w : testFunctions U) :
    l2Inner v.val (lap w.val) = -∑ i, l2Inner (pd i v.val) (pd i w.val) := by
  have hw (i : Fin d) := pd_test w.property i
  have hi (i : Fin d) := test_mul v.property (pd_test (hw i) i)
  unfold l2Inner lap
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => hi i), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := v.val) (g := pd i w.val) (v := EuclideanSpace.single i 1)
    (test_mul (pd_test v.property i) (hw i)) (hi i) (test_mul v.property (hw i))
    (fun x _ => v.property.1.differentiable (by simp) x)
    (fun x _ => (hw i).1.differentiable (by simp) x)

/-- Polarize the lifted norm and transfer the derivatives to the test on the right. -/
private theorem green_core (v w : testFunctions U) :
    l2Inner v.val (lap w.val) = ⟪low (liftCore U v), low (liftCore U w)⟫ -
      ⟪liftCore U v, liftCore U w⟫ := by
  have he := liftNorm (v + w)
  rw [map_add, norm_add_sq_real, liftNorm, liftNorm, mass_add, energy_add] at he
  rw [parts, ← (Represents.core v).inner (Represents.core w)]
  linarith only [he]

/-- Both sides of the test identity are continuous in the lifted first argument.
The representative on the left only needs to lie in the closed form domain. -/
private theorem green {z : H d} {u : Euc d → ℝ} (hu : Represents U z u)
    (w : testFunctions U) :
    l2Inner u (lap w.val) = ⟪low z, low (liftCore U w)⟫ - ⟪z, liftCore U w⟫ := by
  let a : testFunctions U := ⟨lap w.val, lap_test w.property⟩
  rw [hu.inner (Represents.core a)]
  obtain ⟨v, _, _, hv, _⟩ := hu
  have hl := (lowCont.tendsto _).comp hv
  refine tendsto_nhds_unique (hl.inner tendsto_const_nhds)
    (((hl.inner tendsto_const_nhds).sub (hv.inner tendsto_const_nhds)).congr'
      (Eventually.of_forall fun n => ?_))
  exact (green_core (v n) w).symm.trans ((Represents.core (v n)).inner (Represents.core a))

variable {k : ℝ} (S : Patch.Spectrum U k)

/-- The zero-extended representative satisfies the eigenvalue equation inside the domain. -/
theorem weak (j : ℕ) {f : Euc d → ℝ} (hf : f ∈ testFunctions U) :
    (∫ x, S.φ j x * lap f x) = -dirichletEig0 U j * (∫ x, S.φ j x * f x) := by
  let v : testFunctions U := ⟨f, hf⟩
  change l2Inner (S.φ j) (lap v.val) = -dirichletEig0 U j * l2Inner (S.φ j) v.val
  rw [green (S.basis.rep j) v, (S.basis.rep j).inner (Represents.core v),
    (UpperTrial.spectral S.basis.toModes j).2 _ (Represents.core v).mem]
  ring

/-- The Laplacian pairing also admits a form norm bound for tests crossing the boundary. -/
theorem weak_bound (j : ℕ) {f : Euc d → ℝ} (hf : f ∈ testFunctions univ) :
    |∫ x, S.φ j x * lap f x| ≤ Real.sqrt (1 + dirichletEig0 U j) *
      Real.sqrt (mass f + energy f) + Real.sqrt (mass f) := by
  let v : testFunctions (univ : Set (Euc d)) := ⟨f, hf⟩
  have hunit : ‖low (S.b j)‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg _), S.basis.unit j, Real.sqrt_one]
  have hnorm : ‖liftCore univ v‖ = Real.sqrt (mass f + energy f) := by
    rw [← Real.sqrt_sq (norm_nonneg _), liftNorm]
  have hmass : ‖low (liftCore univ v)‖ = Real.sqrt (mass f) := by
    rw [← Real.sqrt_sq (norm_nonneg _), liftMass]
  change |l2Inner (S.φ j) (lap v.val)| ≤ _
  rw [green ((S.basis.rep j).enlarge (subset_univ U)) v, abs_sub_comm]
  refine (abs_sub _ _).trans ((add_le_add (abs_real_inner_le_norm _ _)
    (abs_real_inner_le_norm _ _)).trans ?_)
  rw [hunit, one_mul, hnorm, hmass]
  exact add_le_add (mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le (S.basis.bound j))
    (Real.sqrt_nonneg _)) le_rfl

end Stacks.FreeWave
