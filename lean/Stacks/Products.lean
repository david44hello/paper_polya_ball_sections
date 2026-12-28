-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.Many

@[expose] public noncomputable section
open Drum
namespace Stacks.Domain

variable {U A B : Domain} {k u : ℝ}

/-- Compare the intrinsic time at u with the product time at k. -/
theorem compare_time (hd : A.dim ≤ U.dim) (hu : 0 < u) (huk : u ≤ k) :
    A.loss (A.time u) ≤ A.loss (U.time k) * k^2 / u^2 := by
  have hk := hu.trans_le huk
  have hks := U.time_pos hk
  have hd' : (A.dim : ℝ) ≤ U.dim := by exact_mod_cast hd
  have hlt : A.time u ≤ U.time u :=
    div_le_div_of_nonneg_right hd' (by positivity)
  have hle : U.time k ≤ U.time u :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by gcongr)
  have hdim : (0:ℝ) < U.dim := by exact_mod_cast U.hd
  apply (A.loss_mono (A.time_pos hu).le hlt).trans
  apply (Drum.loss_ratio A.carrier hks hle).trans_eq
  unfold time
  field_simp
  rfl

theorem product_subadd (hs : U.Splits A B) (hk : 0 < k) :
    U.loss (U.time k) ≤ B.size * A.loss (U.time k) + A.size * B.loss (U.time k) := by
  have h := Tensor.subadditive hs (U.time_pos hk)
  unfold fraction at h
  apply ((div_le_iff₀ U.size_pos).mp h).trans_eq
  rw [Regroup.splits_size hs]
  have ha := A.size_pos
  have hb := B.size_pos
  field_simp

/-- Reattach a line to at least fifteen higher-dimensional factors. -/
theorem one_line (sep : CountSeparation)
    (hs : U.Splits A B) (hp : 30 ≤ A.dim) (hq : B.dim = 1) (hk : 0 < k)
    (hnear : ∀ v : ℝ, 0 < v → -0.065 * A.loss (A.time v) ≤ A.deficit v) :
    U.loss (U.time k)/12 ≤ U.deficit k := by
  have hd := hs.1
  have hd' : A.dim ≤ U.dim := by omega
  have hs0 := U.time_pos hk
  have hloss := A.loss_positive hs0
  have hsmall (v : ℝ) (hv : 0 < v) (hvk : v ≤ k) :
      -0.065 * A.loss (U.time k) * k^2 / v^2 ≤ A.deficit v := by
    apply le_trans _ (hnear v hv)
    rw [mul_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonpos_left (compare_time hd' hv hvk) (by norm_num)
  have hmean : A.loss (U.time k) ≤ A.meanDeficit 1 k := by
    have ht := timeScale_pos A.hd zero_le_one hk
    apply le_trans _ (A.means hk le_rfl ht).1
    apply A.loss_mono hs0.le
    unfold time timeScale
    rw [hd, hq, Nat.cast_add, Nat.cast_one]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hp' : (30:ℝ) ≤ A.dim := by exact_mod_cast hp
  have hp0 : (0:ℝ) < A.dim := by linarith
  have hgap (v : ℝ) (hv : 0 < v) (hvk : v ≤ k) :
      -0.065 * A.meanDeficit 1 k * k^2 / v^2 ≤ A.deficit v := by
    apply le_trans _ (hsmall v hv hvk)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonpos_left hmean (by norm_num : (-0.065:ℝ) ≤ 0)) (sq_nonneg _))
      (sq_nonneg _)
  have hl := Half.line_step (by omega : 2 ≤ A.dim) (separated sep (Regroup.splits_symm hs))
    hq hk (θ := 0.065) (by norm_num) (.inr ⟨le_rfl, by linarith⟩) hgap (line_count hq)
  have hx := line_direction (separated sep hs) hl
  have env : A.Envelope k A.size (0.065 * A.loss (U.time k) * k^2) := by
    intro t ht ht'
    have ht0 := Real.sqrt_pos.mpr ht
    have hsq := Real.sq_sqrt ht.le
    have h := hsmall _ ht0 (Real.sqrt_le_iff.mpr ⟨hk.le, ht'⟩)
    rw [Domain.deficit, hsq] at h
    have hw := weylConst_pos le_rfl A.dim
    have hpow : Real.sqrt t ^ A.dim = t ^ ((A.dim:ℝ)/2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast ht.le]
      ring_nf
    rw [hpow] at h
    have hden := mul_pos hw (Real.rpow_pos_of_pos ht ((A.dim:ℝ)/2))
    apply ((div_le_iff₀ hden).mp (le_sub_comm.mp h)).trans_eq
    rw [Real.rpow_sub_one ht.ne']
    ring
  have he := two_moments (by omega) (separated sep hs) hk A.size_pos.le
    (by positivity) env (B.upper_at_one (by linarith) (by positivity))
  have hd1 : (U.dim:ℝ)/A.dim ≤ 31/30 := by
    rw [div_le_iff₀ hp0, hd, hq, Nat.cast_add, Nat.cast_one]
    linarith
  have hy : A.size * B.loss (U.time k) -
      0.065 * (31/30) * (B.size * A.loss (U.time k)) ≤ U.deficit k := by
    rw [Regroup.splits_size hs] at he
    apply le_trans _ he
    have hb := B.size_pos
    have hprod := mul_le_mul_of_nonneg_right hd1 (mul_pos hb hloss).le
    rw [show 0.065 * A.loss (U.time k) * k^2 *
        (1 * ((U.dim:ℝ)/A.dim) * B.size / k^2) =
        0.065 * (U.dim/A.dim : ℝ) * (B.size * A.loss (U.time k)) by field_simp]
    linarith only [hprod]
  linarith only [product_subadd hs hk, hx, hy, mul_pos B.size_pos hloss]

/-- Theorem B1.1, reduced to spectral separation and Proposition B5.1.
The line cases are covered, including open disconnected factors. -/
theorem theorem_B1_1 (sep : CountSeparation)
    (bal : BalanceEstimate) {ι : Type} [Fintype ι] (V : ι → Domain)
    (h : U.Product V) (hn : 16 ≤ Fintype.card ι) (hk : 0 < k) :
    U.loss (U.time k)/1000 ≤ U.deficit k ∧ 0 < U.loss (U.time k)/1000 := by
  classical
  have hp := U.loss_positive (U.time_pos hk)
  refine ⟨?_, by positivity⟩
  by_cases hline : ∃ i, (V i).dim = 1
  · obtain ⟨i, hi⟩ := hline
    by_cases htwo : ∃ j, i ≠ j ∧ (V j).dim = 1
    · obtain ⟨j, hij, hj⟩ := htwo
      obtain ⟨C, R, hU, hC⟩ := Regroup.split_pair h hij (by omega)
      have hdim : 2 ≤ C.dim := by rw [hC.1, hi, hj]
      have hh := (theorem_B1_2 hdim (separated sep hU)
        (separated sep (Regroup.splits_symm hU)) hk
        (fun hq => bal hU hq hk) (fun _ => bal (Regroup.splits_symm hU) hdim hk)).1
        (fun _ hu _ => rectangle (separated sep hC) hi hj hu)
      linarith only [hh, hp, product_subadd hU hk]
    · obtain ⟨A, hA, hU⟩ := Regroup.split_one h i (by omega)
      have hcard : 15 ≤ Fintype.card {j // j ≠ i} := by
        rw [Fintype.card_subtype_compl (· = i), Fintype.card_subtype_eq]
        omega
      have hv (j : {j // j ≠ i}) : 2 ≤ (V j).dim := by
        have hpos := (V j).hd
        have hne : (V j).dim ≠ 1 := fun he => htwo ⟨j, j.property.symm, he⟩
        omega
      have hd := dimension_lower hA hv
      have hh := one_line sep hU (by omega) hi hk
        (fun _ hu => many_near bal hA hv hcard hu)
      linarith only [hp, hh]
  · have hv (i : ι) : 2 ≤ (V i).dim := by
      have hpos := (V i).hd
      have hne : (V i).dim ≠ 1 := fun he => hline ⟨i, he⟩
      omega
    have hh := many_large bal h hv hn hk
    unfold fraction relative at hh
    rw [div_right_comm, div_le_div_iff_of_pos_right U.size_pos] at hh
    exact hh

end Stacks.Domain
