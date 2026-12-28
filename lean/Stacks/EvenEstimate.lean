-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.EvenPoisson

@[expose] public section

noncomputable section

namespace Stacks.Even

open MeasureTheory Set Filter Polynomial
open scoped Topology Real ContDiff

/-! ### Uniform L⁴ control on the interval -/

variable {R ε : ℝ} {b : ℝ → ℝ}

theorem fourth_re_le (z : ℂ) :
    z.re ^ 4 ≤ 2 * (z ^ 4).re + 34 * z.im ^ 4 := by
  rw [show z ^ 4 = z ^ 2 * z ^ 2 by ring, sq, Complex.mul_re, Complex.mul_re, Complex.mul_im]
  linarith only [sq_nonneg (z.re ^ 2 - 6 * z.im ^ 2)]

theorem cauchy_re_fourth (hR : 0 < R) (hb : MemLp b 4 (volume.restrict (Ioo (-R) R)))
    (hε : 0 < ε) (hle : ε ≤ 1) :
    (∫ x in Ioo (-R) R, (cauchy R b (point x ε)).re ^ 4) ≤
      2 * ((∫ s in Ioo (-R) R, ‖b s‖) ^ 4 * (2 * (R + 1) + 2)) +
      34 * (π ^ 3 * ∫ s in Ioo (-R) R, b s ^ 4 * π) := by
  let a := R + 1
  let Z (x : ℝ) := cauchy R b (point x ε)
  have hbi : IntegrableOn b (Ioo (-R) R) := hb.integrable (by norm_num)
  have hc : Continuous Z := cauchy_continuous hbi hε
  have hreal : IntegrableOn (fun x => (Z x).re ^ 4) (Ioc (-a) a) :=
    ((Complex.continuous_re.comp hc).pow 4).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have him : IntegrableOn (fun x => (Z x).im ^ 4) (Ioc (-a) a) :=
    ((Complex.continuous_im.comp hc).pow 4).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hz : IntegrableOn (fun x => Z x ^ 4) (Ioc (-a) a) :=
    (hc.pow 4).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hr : IntegrableOn (fun x => (Z x ^ 4).re) (Ioc (-a) a) :=
    (Complex.continuous_re.comp (hc.pow 4)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hs : Ioo (-R) R ⊆ Ioc (-a) a := by
    intro x hx
    unfold a
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  refine (setIntegral_mono_set hreal (.of_forall fun _ => by dsimp only; positivity)
    (Eventually.of_forall fun _ hx => hs hx)).trans ?_
  refine (integral_mono hreal ((hr.const_mul 2).add (him.const_mul 34))
    (fun x => fourth_re_le (Z x))).trans ?_
  simp only [Pi.add_apply, integral_add (hr.const_mul 2) (him.const_mul 34), integral_const_mul]
  have he : (∫ x in Ioc (-a) a, (Z x ^ 4).re) = (∫ x in Ioc (-a) a, Z x ^ 4).re :=
    integral_re hz
  rw [he]
  exact add_le_add
    (mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans
      (contour_bound hR hbi hε hle)) (by norm_num))
    (mul_le_mul_of_nonneg_left (im_fourth_integral hb hε a) (by norm_num))

theorem continuous_regularized (hb : IntegrableOn b (Ioo (-R) R)) (hε : 0 < ε) :
    Continuous (regularized R b ε) := by
  have he : regularized R b ε = fun x => (cauchy R b (point x ε)).re / π := by
    ext x
    rw [cauchy_re hb hε, mul_div_cancel_left₀ _ Real.pi_ne_zero]
  rw [he]
  exact (Complex.continuous_re.comp (cauchy_continuous hb hε)).div_const π

theorem regularized_memLp (hb : IntegrableOn b (Ioo (-R) R)) (hε : 0 < ε) :
    MemLp (regularized R b ε) 4 (volume.restrict (Ioo (-R) R)) := by
  have hc := continuous_regularized hb hε
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc.continuousOn (s := Icc (-R) R))
  apply MemLp.of_bound hc.aestronglyMeasurable C
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact hC x (Ioo_subset_Icc_self hx)

theorem uniform_fourth (hR : 0 < R) (hb : MemLp b 4 (volume.restrict (Ioo (-R) R))) :
    ∃ M : ℝ, ∀ ε ∈ Ioc (0 : ℝ) 1,
      (∫ x in Ioo (-R) R, ‖regularized R b ε x‖ ^ (4 : ℝ)) ≤ M := by
  refine ⟨(2 * ((∫ s in Ioo (-R) R, ‖b s‖) ^ 4 * (2 * (R + 1) + 2)) +
      34 * (π ^ 3 * ∫ s in Ioo (-R) R, b s ^ 4 * π)) / π ^ 4, ?_⟩
  intro ε hε
  have he := cauchy_re_fourth hR hb hε.1 hε.2
  have hi : IntegrableOn b (Ioo (-R) R) := hb.integrable (by norm_num)
  simp only [cauchy_re hi hε.1, mul_pow, integral_const_mul] at he
  rw [le_div_iff₀ (by positivity), mul_comm]
  have heq (x : ℝ) : ‖x‖ ^ (4 : ℝ) = x ^ 4 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.norm_eq_abs,
      Even.pow_abs (by norm_num : Even (4 : ℕ))]
  simp only [heq]
  exact he

/-- Uniform dual estimate for use with smooth cutoffs. -/
theorem uniform_pairing_bound (hR : 0 < R) (hb : MemLp b 4 (volume.restrict (Ioo (-R) R))) :
    ∃ M : ℝ, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ w : ℝ → ℝ,
      MemLp w (ENNReal.ofReal (4 / 3)) (volume.restrict (Ioo (-R) R)) →
      ‖∫ x in Ioo (-R) R, regularized R b ε x * w x‖ ≤
        M * (∫ x in Ioo (-R) R, ‖w x‖ ^ (4 / 3 : ℝ)) ^ (1 / (4 / 3) : ℝ) := by
  obtain ⟨M, hM⟩ := uniform_fourth hR hb
  refine ⟨M ^ (1 / 4 : ℝ), ?_⟩
  intro ε hε w hw
  have hpq : Real.HolderConjugate 4 (4 / 3) := Real.holderConjugate_iff.mpr (by norm_num)
  have hi : MemLp (regularized R b ε) (ENNReal.ofReal 4) (volume.restrict (Ioo (-R) R)) := by
    simpa using regularized_memLp (hb.integrable (by norm_num)) hε.1
  apply (norm_integral_le_integral_norm _).trans
  simp only [norm_mul]
  exact (integral_mul_norm_le_Lp_mul_Lq hpq hi hw).trans
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (integral_nonneg fun _ => by positivity)
      (hM ε hε) (by norm_num)) (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _))

end Stacks.Even
end
