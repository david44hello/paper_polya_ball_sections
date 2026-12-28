-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.MicroChange

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Packets Stacks.FreeWave Metric
open scoped ContDiff RealInnerProductSpace FourierTransform
namespace Stacks.Micro
variable {d : ℕ} {D : Set (Euc d)} {k : ℝ} (S : Patch.Spectrum D k)
    {v : Euc d → ℝ} {w : Euc d} {A : ℝ}

open Stacks.Short Stacks.Polytope Stacks.Billiard
variable {U : ℕ → Set (Euc d)} {q R : ℕ → ℝ}
    (T : ∀ j, Patch.Spectrum (U j) (q j))

variable {E K : Set (Euc d)} {r a b : ℝ}

structure Screen (d : ℕ) (r : ℝ) where
  χ : Euc d → ℝ
  smooth : ContDiff ℝ ∞ χ
  bound : ∀ x, |χ x| ≤ 1
  one : ∀ x : Euc d, ‖x‖ ≤ r+2 → χ x = 1
  support : tsupport χ ⊆ closedBall 0 (r+3)

theorem screen (d : ℕ) (r : ℝ) : Nonempty (Screen d r) := by
  let s := ball (0:Euc d) (r+3)
  obtain ⟨χ,hχ,hb,hs,he⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    (isOpen_ball (x := (0:Euc d)) (ε := r+3)) isClosed_closedBall
    (closedBall_subset_ball (show r+2 < r+3 by linarith))
  refine ⟨⟨χ,hχ,fun x => ?_,fun x hx => (he x).mp (mem_closedBall_zero_iff.mpr hx),?_⟩⟩
  · obtain ⟨hp,hu⟩ := hb (mem_range_self x)
    rwa [abs_of_nonneg hp]
  exact closure_minimal (hs.le.trans ball_subset_closedBall) isClosed_closedBall

variable (A : Identifies U E (r+4)) (B : Screen d r)

def crop (g : ℕ → ℝ → Euc d → ℂ) (j : ℕ) (t : ℝ) (x : Euc d) : ℂ :=
  (B.χ (A.e j x) : ℂ) * g j t (A.e j x)

theorem crop_int (g : ℕ → ℝ → Euc d → ℂ)
    (hg : ∀ j t, Integrable (g j t) ∧ MemLp (g j t) 2) :
    ∀ᶠ j in atTop, ∀ t, Integrable (crop A B g j t) ∧ MemLp (crop A B g j t) 2 := by
  have hc := A.backward.jac (fun j => (A.smooth j).2)
  filter_upwards [hc] with j hj t
  let f := fun y => (B.χ y : ℂ) * g j t y
  have he : ∀ y, ‖f y‖ ≤ ‖g j t y‖ := by
    intro y
    unfold f
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (B.bound y)
  have hm : AEStronglyMeasurable f volume :=
    (Complex.continuous_ofReal.comp B.smooth.continuous).aestronglyMeasurable.mul
      (hg j t).2.aestronglyMeasurable
  have hi := (hg j t).1.mono hm (.of_forall he)
  have h2 := (hg j t).2.mono hm (.of_forall he)
  have h₁ := change_int (A.e j) (A.smooth j).2 hj hi
  refine ⟨h₁,(memLp_two_iff_integrable_sq_norm h₁.1).mpr ?_⟩
  have hs := (memLp_two_iff_integrable_sq_norm hm).mp h2
  have ht := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume MeasurableSet.univ
    (fun z _ => ((A.smooth j).2.differentiable (by simp) z).hasFDerivAt.hasFDerivWithinAt)
    (A.e j).symm.injective.injOn (fun z => ‖f (A.e j z)‖^2)
  simp only [Set.image_univ,(A.e j).symm.surjective.range_eq,integrableOn_univ,
    (A.e j).apply_symm_apply] at ht
  exact ht.mpr (hs.bdd_smul (φ := fun x => |(fderiv ℝ (A.e j).symm x).det|) 2 ((ContinuousLinearMap.continuous_det.comp
    ((A.smooth j).2.continuous_fderiv (by simp))).abs.aestronglyMeasurable)
    (.of_forall fun x => by rw [Real.norm_eq_abs,abs_abs];exact hj _))

end Stacks.Micro
