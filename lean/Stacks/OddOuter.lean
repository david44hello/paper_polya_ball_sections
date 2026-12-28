-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.OddBinet
public import Stacks.OddKernel
public import Stacks.OddPhi

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Matrix

namespace Stacks.Odd


variable {L : ℕ} {x y : Fin L → ℝ} {T : ℝ}

def orientation (L : ℕ) : ℝ := (-1) ^ (L * (L - 1) / 2)

theorem vandermonde_pos (h : StrictMono x) : 0 < (vandermonde x).det := by
  rw [det_vandermonde]
  exact Finset.prod_pos fun i _ => Finset.prod_pos fun j hj =>
    sub_pos.mpr (h (Finset.mem_Ioi.mp hj))

theorem vandermonde_neg (x : Fin L → ℝ) :
    (vandermonde (fun i => -x i)).det = orientation L * (vandermonde x).det := by
  have hm : vandermonde (fun i => -x i) =
      of fun i (j : Fin L) => (-1 : ℝ) ^ (j : ℕ) * vandermonde x i j := by
    ext i j
    simp only [vandermonde_apply, of_apply, ← mul_pow, neg_one_mul]
  have he : (∑ j : Fin L, (j : ℕ)) = L * (L - 1) / 2 :=
    (Fin.sum_univ_eq_sum_range (fun k => k) L).trans (Finset.sum_range_id L)
  rw [hm, det_mul_row (fun j : Fin L => (-1 : ℝ) ^ (j : ℕ)), Finset.prod_pow_eq_pow_sum, he]
  rfl

def triangular (L : ℕ) (s : ℝ) : Matrix (Fin L) (Fin L) ℝ :=
  of fun a k => coeff L s a k

theorem det_triangular_pos (L : ℕ) (s : ℝ) : 0 < (triangular L s).det := by
  have hu : (triangular L s).IsLowerTriangular := by
    intro i j hij
    exact coeff_above _ _ hij
  rw [det_of_isLowerTriangular _ hu]
  exact Finset.prod_pos fun i _ => coeff_diag_pos s i.isLt

theorem det_jet (s : ℝ) (hx : ∀ i, 0 < x i) :
    (sample (fun a : Fin L => jet L s a) x).det =
    (∏ i, phi L s (x i)) * ((triangular L s).det *
      (vandermonde (fun i => (x i)⁻¹)).det) := by
  have hm : sample (fun a : Fin L => jet L s a) x =
      of fun a i => phi L s (x i) *
        (triangular L s * (vandermonde (fun i => (x i)⁻¹))ᵀ) a i := by
    ext a i
    simp only [sample, of_apply, triangular]
    exact jet_polynomial _ a.isLt (hx i)
  rw [hm, det_mul_row (fun i => phi L s (x i)), det_mul, det_transpose]

def left (L : ℕ) (T : ℝ) (a : Fin L) (t : ℝ) : ℝ := jet L 1 a (T - t)

def right (L : ℕ) (a : Fin L) : ℝ → ℝ := jet L (-1) a

theorem left_pos (hx : StrictMono x) (hT : ∀ i, x i < T) :
    0 < (sample (left L T) x).det := by
  change 0 < (sample (fun a : Fin L => jet L 1 a) (fun i => T - x i)).det
  have hp (i) := sub_pos.mpr (hT i)
  rw [det_jet 1 hp]
  refine mul_pos (Finset.prod_pos fun i _ => phi_pos (Nat.zero_lt_of_lt i.isLt) 1 (hp i))
    (mul_pos (det_triangular_pos _ _) (vandermonde_pos ?_))
  exact fun i j hij => inv_strictAnti₀ (hp j) (sub_lt_sub_left (hx hij) T)

theorem right_pos (hy : StrictMono y) (h0 : ∀ j, 0 < y j) :
    0 < orientation L * (sample (right L) y).det := by
  unfold right
  rw [det_jet (-1) h0, mul_left_comm, mul_left_comm (orientation L), ← vandermonde_neg]
  refine mul_pos (Finset.prod_pos fun j _ => phi_pos (Nat.zero_lt_of_lt j.isLt) _ (h0 j))
    (mul_pos (det_triangular_pos _ _) (vandermonde_pos ?_))
  exact fun i j hij => neg_lt_neg (inv_strictAnti₀ (h0 i) (hy hij))

/-- With the final determinant transposed, this is the signed
three-determinant integrand in the two ordered simplices. -/
def density (T : ℝ) (x y : Fin L → ℝ) : ℝ :=
  orientation L * (sample (left L T) x).det * ((middle x y).det * (sample (right L) y).det)

theorem density_pos (h : Interlaces x y) (h0 : ∀ i, 0 < y i) (hT : ∀ i, x i < T) :
    0 < density T x y := by
  rw [density, det_middle_one h.staircase, one_mul, mul_comm (orientation L), mul_assoc]
  exact mul_pos (left_pos h.strictMono.1 hT) (right_pos h.strictMono.2 h0)

theorem staircase_strict {x y : Fin L → ℝ} (h : Staircase x y) : StrictMono x ∧ StrictMono y := by
  have hd i := (h i i).mpr le_rfl
  have hu i j (hij : i < j) : x i ≤ y j := not_lt.mp (fun h' => hij.not_ge ((h i j).mp h'))
  exact ⟨fun i j hij => (hu i j hij).trans_lt (hd j),
    fun i j hij => (hd i).trans_le (hu i j hij)⟩

theorem density_sorted_nonneg (hx : Monotone x) (hy : Monotone y)
    (h0 : ∀ i, 0 < y i) (hT : ∀ i, x i < T) : 0 ≤ density T x y := by
  rw [density, det_middle hx hy]
  split
  · rename_i h
    rw [one_mul, mul_comm (orientation L), mul_assoc]
    exact (mul_pos (left_pos (staircase_strict h).1 hT)
      (right_pos (staircase_strict h).2 h0)).le
  · simp

theorem density_permute_left (σ : Equiv.Perm (Fin L)) :
    density T (x ∘ σ) y = density T x y := by
  unfold density
  rw [show sample (left L T) (x ∘ σ) = (sample (left L T) x).submatrix id σ from rfl,
    show middle (x ∘ σ) y = (middle x y).submatrix σ id from rfl,
    det_permute, det_permute']
  linear_combination orientation L * (sample (left L T) x).det * (middle x y).det *
    (sample (right L) y).det * sign_sq σ

theorem density_permute_right (σ : Equiv.Perm (Fin L)) :
    density T x (y ∘ σ) = density T x y := by
  unfold density
  rw [show sample (right L) (y ∘ σ) = (sample (right L) y).submatrix id σ from rfl,
    show middle x (y ∘ σ) = (middle x y).submatrix id σ from rfl,
    det_permute', det_permute']
  linear_combination orientation L * (sample (left L T) x).det * (middle x y).det *
    (sample (right L) y).det * sign_sq σ

theorem density_nonneg (h0 : ∀ i, 0 < y i) (hT : ∀ i, x i < T) :
    0 ≤ density T x y := by
  rw [← density_permute_left (Tuple.sort x), ← density_permute_right (Tuple.sort y)]
  exact density_sorted_nonneg (Tuple.monotone_sort x) (Tuple.monotone_sort y)
    (fun i => h0 _) (fun i => hT _)

end Stacks.Odd

end
