-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Drum.Proofs.Axial
public import Stacks.Ball
public import Stacks.Ellipsoid
public import Stacks.CompressionTrace

@[expose] public noncomputable section
open Drum Drum.Axial Real MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace Stacks.Compression

variable {n d m : ℕ}

open Stationary
variable {S : Set (Euc n)}

theorem symbol (u : RealSpace n) :
    ((full n).op u : CSpace n) = ballFourierMultiplier n 1 u := by
  apply (fourierL2 n).injective
  apply Lp.ext
  filter_upwards [(full n).formula u, fourier_ballFourierMultiplier 1 (u : CSpace n)]
    with p hp hq
  change hat n ((full n).op u) p = _ 
  rw [hp,hq]
  have h : (full n).a p = hemisphereSymbol 1 ((2*π) • p) := by
    simp only [full,hemi,hemisphereSymbol,one_pow,rad]
    rcases le_total 0 (1 - ‖(2*π) • p‖^2) with hp|hp
    · rw [max_eq_left hp]
    · rw [max_eq_right hp,Real.sqrt_eq_zero_of_nonpos hp,Real.sqrt_zero]
  rw [h]
  rfl

def masked (ho : IsOpen S) :=
  (sectionMask S ho.measurableSet).M.comp (full n).op

theorem masked_eq (ho : IsOpen S) (u : RealSpace n) :
    (masked ho u : CSpace n) = indicatorL2 S ho.measurableSet (ballFourierMultiplier n 1 u) := by
  rw [← symbol u]
  apply Lp.ext
  refine EventuallyEq.trans (restrict_eq ho.measurableSet ((full n).op u)) ?_
  refine EventuallyEq.trans ?_ (coeFn_indicatorL2 _ _ _).symm
  refine ae_of_all _ fun x => ?_
  by_cases h : x ∈ S <;> simp [h]

theorem supported_test (ho : IsOpen S) {v : Euc n → ℝ} (hv : v ∈ testFunctions S)
    (hc : compactTest v) : Ball.SupportedH1 S (inj v hc) := by
  refine ⟨(inj_energy hc).1, (ae_restrict_iff' ho.measurableSet.compl).mpr ?_⟩
  filter_upwards [inj_coe hc] with x hx hx'
  have hz : v x = 0 := by
    by_contra hn
    exact hx' (hv.2.2 (subset_tsupport v (Function.mem_support.mpr hn)))
  simp [hx,hz]

/-- Only the weak inequality on smooth tests is needed here. The trace
on a finite-dimensional space provides strictness at the closed cutoff. -/
theorem section_bound (est : Ball.Estimate n) (ho : IsOpen S)
    (hS : Ellipsoid.EmptyOrBall S)
    {v : Euc n → ℝ} (hv : v ∈ testFunctions S) (hc : compactTest v) :
    mass v - energy v ≤ ‖masked ho (inj v hc)‖^2 := by
  let u := inj v hc
  have h : 0 ≤ Ball.form S 1 u := by
    by_cases hu : (u : CSpace n) = 0
    · rw [hu]
      simp [Ball.form,Ball.kinetic,Ball.density,Ball.output]
    rcases hS with he|⟨c,r,hr,he⟩
    · have hx := (supported_test ho hv hc).2
      rw [he,compl_empty,Measure.restrict_univ] at hx
      apply (hu _).elim
      apply Lp.ext
      filter_upwards [hx,Lp.coeFn_zero ℂ 2 (volume : Measure (Euc n))] with x h1 h2
      exact h1.trans h2.symm
    · have ht := supported_test ho hv hc
      rw [he] at ht ⊢
      exact (est c r 1 hr zero_le_one u ht hu).le
  have hE : Ball.kinetic (u : CSpace n) = energy v := (inj_energy hc).2
  have hM : ‖(u : CSpace n)‖^2 = mass v := inj_mass hc
  have hW : ‖masked ho u‖^2 = Ball.output S 1 u := by
    change ‖(masked ho u : CSpace n)‖^2 = _
    rw [masked_eq, norm_sq_indicatorL2]
    rfl
  rw [Ball.form,hE,hM,one_pow,one_mul,← hW] at h
  change _ ≤ ‖masked ho u‖^2
  linarith

def metricForm (n : ℕ) (ρ : ℝ) : LinearMap.BilinForm ℝ (RealSpace n) :=
  let T := (half n).op
  LinearMap.compl₂ ((innerₗ (RealSpace n)).comp T) T + ρ • innerₗ (RealSpace n)

theorem form_apply (ρ : ℝ) (u v : RealSpace n) :
    metricForm n ρ u v = ⟪(half n).op u,(half n).op v⟫ + ρ * ⟪u,v⟫ := rfl

theorem form_diag (ρ : ℝ) (u : RealSpace n) :
    metricForm n ρ u u = ‖(half n).op u‖^2 + ρ * ‖u‖^2 := by
  rw [form_apply,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]

theorem test_form {ρ : ℝ} (hρ : 0 < ρ) (ho : IsOpen S)
    {u : RealSpace n} (hu : Fits ho u) :
    ‖masked ho u‖^2 ≤ 2 * metricForm n ρ u (masked ho u) - ‖masked ho u‖^2 := by
  let M := sectionMask S ho.measurableSet
  have he : ⟪u,masked ho u⟫ = ‖(half n).op u‖^2 := by
    change ⟪u,M.M ((full n).op u)⟫ = _
    rw [← M.symm, show M.M u = u from hu, ← half_square, ← (half n).symmetric,
      real_inner_self_eq_norm_sq]
  rw [form_apply,← (half n).symmetric,half_square,he]
  have hw : ⟪(full n).op u,masked ho u⟫ = ‖masked ho u‖^2 := M.inner_M _
  rw [hw]
  linarith [mul_nonneg hρ.le (sq_nonneg ‖(half n).op u‖)]

end Stacks.Compression
