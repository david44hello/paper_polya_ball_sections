-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Matrix

namespace Stacks.Odd


variable {L : ℕ}

/-- A family of functions evaluated at the nodes, with nodes indexing columns. -/
def sample (F : Fin L → ℝ → ℝ) (x : Fin L → ℝ) : Matrix (Fin L) (Fin L) ℝ :=
  of fun i j => F i (x j)

def moments (μ : Measure ℝ) (F G : Fin L → ℝ → ℝ) : Matrix (Fin L) (Fin L) ℝ :=
  of fun i j => ∫ t, F i t * G j t ∂μ

abbrev cube (L : ℕ) (μ : Measure ℝ) := Measure.pi (fun _ : Fin L => μ)

theorem sign_sq (σ : Equiv.Perm (Fin L)) :
    ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign σ : ℤ) : ℝ) = 1 := by
  rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
  simp

variable {μ : Measure ℝ} [SigmaFinite μ]

/-- Columnwise integration of the determinant, including absolute integrability. -/
theorem integrate_columns (A : Fin L → Fin L → ℝ → ℝ)
    (h : ∀ i j, Integrable (A i j) μ) :
    Integrable (fun x => (of fun i j => A i j (x j)).det) (cube L μ) ∧
    (∫ x, (of fun i j => A i j (x j)).det ∂cube L μ) =
      (of fun i j => ∫ t, A i j t ∂μ).det := by
  simp only [det_apply', of_apply]
  have hi (σ : Equiv.Perm (Fin L)) (_ : σ ∈ Finset.univ) :
      Integrable (fun x : Fin L → ℝ =>
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ j, A (σ j) j (x j)) (cube L μ) :=
    (Integrable.fintype_prod (f := fun j => A (σ j) j) (μ := fun _ => μ)
      (fun j => h _ _)).const_mul _
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [integral_const_mul, integral_fintype_prod_eq_prod (fun j => A (σ j) j)]

/-- Continuous Cauchy–Binet (Andréief) on the whole product space.
Only the pairwise products need be integrable. -/
theorem andreief {F G : Fin L → ℝ → ℝ}
    (h : ∀ i j, Integrable (fun t => F i t * G j t) μ) :
    Integrable (fun x => (sample F x).det * (sample G x).det) (cube L μ) ∧
    (∫ x, (sample F x).det * (sample G x).det ∂cube L μ) =
      (L.factorial : ℝ) * (moments μ F G).det := by
  let term (σ : Equiv.Perm (Fin L)) (x : Fin L → ℝ) : ℝ :=
    ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      (of fun i j => G (σ j) (x j) * F i (x j)).det
  have he (x : Fin L → ℝ) :
      (sample F x).det * (sample G x).det = ∑ σ, term σ x := by
    rw [det_apply' (sample G x), Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hc := det_mul_row (fun j => G (σ j) (x j)) (sample F x)
    unfold term
    change _ = _ * (of fun i j => G (σ j) (x j) * sample F x i j).det
    rw [hc]
    simp only [sample, of_apply]
    ring
  have ht (σ : Equiv.Perm (Fin L)) :
      Integrable (term σ) (cube L μ) ∧
      (∫ x, term σ x ∂cube L μ) = (moments μ F G).det := by
    have hi := integrate_columns (μ := μ) (fun i j t => G (σ j) t * F i t)
      (fun i j => by simpa only [mul_comm] using h i (σ j))
    refine ⟨hi.1.const_mul _, ?_⟩
    unfold term
    rw [integral_const_mul, hi.2]
    have hm : (of fun i j => ∫ t, G (σ j) t * F i t ∂μ) =
        (moments μ F G).submatrix id σ := by
      ext i j
      simp [moments, mul_comm]
    rw [hm, det_permute', ← mul_assoc, sign_sq, one_mul]
  simp_rw [he]
  refine ⟨integrable_finsetSum _ (fun σ _ => (ht σ).1), ?_⟩
  rw [integral_finsetSum _ (fun σ _ => (ht σ).1)]
  simp [fun σ => (ht σ).2, Fintype.card_perm]

end Stacks.Odd

end
