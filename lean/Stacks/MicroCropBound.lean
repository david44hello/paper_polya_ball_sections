-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.MicroCrop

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

variable (A : Identifies U E (r+4)) (B : Screen d r)

theorem crop_gap {j : ℕ} (hj : ∀ x, |(fderiv ℝ (A.e j).symm x).det| ≤ 2)
    (hid : ∀ x ∈ K, A.e j x = x) (hk : K ⊆ ball 0 (r+2))
    {u : Euc d → ℂ} (hu : ∀ x ∉ K, u x = 0) (g : ℕ → ℝ → Euc d → ℂ) (t : ℝ)
    (hi : Integrable (fun z => ‖u z - g j t z‖^2)) :
    (∫ x, ‖u x - crop A B g j t x‖^2) ≤ 2 * ∫ x, ‖u x - g j t x‖^2 := by
  have he y : u ((A.e j).symm y) = (B.χ y:ℂ)*u y := by
    by_cases hy : y ∈ K
    · rw [(A.e j).symm_apply_eq.mpr (hid y hy).symm,B.one y (mem_ball_zero_iff.mp (hk hy)).le,
        Complex.ofReal_one,one_mul]
    have ht : (A.e j).symm y ∉ K := fun h => hy (by
      have hh := hid _ h
      rw [(A.e j).apply_symm_apply] at hh
      exact hh.symm ▸ h)
    rw [hu y hy,hu _ ht,mul_zero]
  let F := fun y => ‖u ((A.e j).symm y) - (B.χ y:ℂ) * g j t y‖^2
  have hE (x) : ‖u x - crop A B g j t x‖^2 = F (A.e j x) := by
    simp only [F,crop,(A.e j).symm_apply_apply]
  simp_rw [hE]
  rw [change_integral (A.e j) (A.smooth j).2 F,← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun _ => mul_nonneg (abs_nonneg _) (sq_nonneg _))
    (hi.const_mul _) (.of_forall fun x => ?_)
  apply mul_le_mul (hj x) _ (sq_nonneg _) zero_le_two
  rw [he,← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) (B.bound _)) 2

theorem crop_scan (v : Euc d → ℝ) (g : ℕ → ℝ → Euc d → ℂ)
    {j : ℕ} (hid : ∀ x ∈ tsupport v, A.e j x = x) (hk : tsupport v ⊆ ball 0 (r+2)) (t : ℝ) :
    probe v (crop A B g j t) = probe v (g j t) := by
  have he (x) : (v x:ℂ)*crop A B g j t x = (v x:ℂ)*g j t x := by
    by_cases hx : v x = 0
    · simp [hx]
    have hh := subset_tsupport v hx
    rw [crop,hid _ hh,B.one x (mem_ball_zero_iff.mp (hk hh)).le,Complex.ofReal_one,one_mul]
  ext p
  simp only [probe,he]

end Stacks.Micro
