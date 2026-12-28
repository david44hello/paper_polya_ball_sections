-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Matrix

namespace Stacks.Odd


/-- The exponent of each of the two gamma kernels. -/
def exponent (L : ℕ) : ℝ := L - 3 / 2

def scale (L : ℕ) : ℝ := (Real.Gamma ((L : ℝ) - 1 / 2))⁻¹

/-- Set `s = 1` or `s = -1` for the two factors. -/
def phi (L : ℕ) (s t : ℝ) : ℝ :=
  if 0 < t then scale L * (t ^ exponent L * Real.exp (s * t)) else 0

/-- Classical derivatives on the positive axis, extended by zero.
The point value at zero plays no role in any integral. -/
def jet (L : ℕ) (s : ℝ) (a : ℕ) (t : ℝ) : ℝ :=
  if 0 < t then iteratedDeriv a (phi L s) t else 0

def falling (p : ℝ) (k : ℕ) : ℝ := ∏ j ∈ Finset.range k, (p - j)

def coeff (L : ℕ) (s : ℝ) (a k : ℕ) : ℝ :=
  a.choose k * falling (exponent L) k * s ^ (a - k)

variable {L a k : ℕ} {s t T : ℝ}

theorem phi_pos (hL : 1 ≤ L) (s : ℝ) (ht : 0 < t) : 0 < phi L s t := by
  have hl : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hg := Real.Gamma_pos_of_pos (show 0 < (L : ℝ) - 1 / 2 by linarith)
  rw [phi, ite_eq_left ht, scale]
  positivity

theorem jet_zero (L : ℕ) (s : ℝ) : jet L s 0 = phi L s := by
  funext t
  by_cases h : 0 < t <;> simp [jet, h, phi]

theorem jet_nonpos (L a : ℕ) (s : ℝ) (ht : t ≤ 0) : jet L s a t = 0 :=
  ite_eq_right ht.not_gt

theorem rpow_iterated (p : ℝ) (a : ℕ) (ht : 0 < t) :
    iteratedDeriv a (fun u : ℝ => u ^ p) t = falling p a * t ^ (p - a) := by
  induction a generalizing t with
  | zero => simp [falling]
  | succ a ih =>
    rw [iteratedDeriv_succ]
    have he : iteratedDeriv a (fun u : ℝ => u ^ p) =ᶠ[𝓝 t]
        fun u => falling p a * u ^ (p - a) :=
      (eventually_gt_nhds ht).mono fun u hu => ih hu
    rw [he.deriv_eq, ((Real.hasDerivAt_rpow_const (p := p - a) (.inl ht.ne')).const_mul
      (falling p a)).deriv]
    unfold falling
    rw [Finset.prod_range_succ, Nat.cast_succ, ← sub_sub, mul_assoc]

theorem jet_expansion (L a : ℕ) (s : ℝ) (ht : 0 < t) :
    jet L s a t = ∑ k ∈ Finset.range (a + 1),
      (scale L * coeff L s a k) * (t ^ (exponent L - k) * Real.exp (s * t)) := by
  have he : phi L s =ᶠ[𝓝 t] fun u => scale L * (u ^ exponent L * Real.exp (s * u)) :=
    (eventually_gt_nhds ht).mono fun _ hu => ite_eq_left hu
  have hd : ContDiffAt ℝ a (fun u : ℝ => Real.exp (s * u)) t := by fun_prop
  rw [jet, ite_eq_left ht, he.iteratedDeriv_eq a, iteratedDeriv_const_mul_field,
    iteratedDeriv_fun_mul (Real.contDiffAt_rpow_const_of_ne ht.ne') hd, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [rpow_iterated _ _ ht, iteratedDeriv_exp_const_mul]
  unfold coeff
  ring

theorem coeff_above (L : ℕ) (s : ℝ) (h : a < k) : coeff L s a k = 0 := by
  simp [coeff, Nat.choose_eq_zero_of_lt h]

theorem exponent_pos (h : k + 1 < L) : 0 < exponent L - k := by
  have h' : (k : ℝ) + 2 ≤ L := by exact_mod_cast h
  unfold exponent
  linarith

theorem coeff_diag_pos (s : ℝ) (ha : a < L) : 0 < coeff L s a a := by
  simp only [coeff, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one]
  refine Finset.prod_pos fun j hj => exponent_pos ?_
  have := Finset.mem_range.mp hj
  omega

/-- Factor out `phi` and use the coordinate `1/t`. -/
theorem jet_polynomial (s : ℝ) (ha : a < L) (ht : 0 < t) :
    jet L s a t = phi L s t * ∑ k : Fin L, coeff L s a k * (t⁻¹) ^ (k : ℕ) := by
  rw [jet_expansion _ _ _ ht,
    Fin.sum_univ_eq_sum_range (fun k => coeff L s a k * t⁻¹ ^ k),
    ← Finset.sum_subset (Finset.range_mono ha)
      (f := fun k => coeff L s a k * t⁻¹ ^ k) (by
        intro k _ hk
        rw [coeff_above _ _ (by simp at hk; omega : a < k), zero_mul]),
    Finset.mul_sum, phi, ite_eq_left ht]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Real.rpow_sub_natCast ht.ne', inv_pow, div_eq_mul_inv]
  ring

end Stacks.Odd

end
