-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.EvenContour

@[expose] public section

noncomputable section

namespace Stacks.Even

open MeasureTheory Set Filter Polynomial
open scoped Topology Real ContDiff

/-! ### Fourth moments of the imaginary part -/

variable {R ε : ℝ} {b : ℝ → ℝ}

def poisson (ε u : ℝ) : ℝ := ε / (u ^ 2 + ε ^ 2)

theorem poisson_nonneg (hε : 0 < ε) (u : ℝ) : 0 ≤ poisson ε u := by
  unfold poisson
  positivity

theorem poisson_continuous (hε : 0 < ε) : Continuous (poisson ε) :=
  Continuous.div continuous_const (by fun_prop) (fun _ => by positivity)

theorem poisson_bound (hε : 0 < ε) (u : ℝ) : ‖poisson ε u‖ ≤ 1 / ε := by
  rw [Real.norm_eq_abs, abs_of_nonneg (poisson_nonneg hε u), poisson,
    div_le_div_iff₀ (by positivity) hε]
  nlinarith [sq_nonneg u]

theorem poisson_mass (hε : 0 < ε) : (∫ x, poisson ε x) = π := by
  have he (x : ℝ) : poisson ε x = ε⁻¹ * (1 + (x / ε) ^ 2)⁻¹ := by
    unfold poisson
    field_simp
    ring
  simp only [he, integral_const_mul]
  rw [Measure.integral_comp_div (fun x => (1 + x ^ 2)⁻¹), integral_univ_inv_one_add_sq,
    smul_eq_mul, abs_of_pos hε, inv_mul_cancel_left₀ hε.ne']

theorem poisson_integrable (hε : 0 < ε) : Integrable (poisson ε) := by
  by_contra hi
  exact Real.pi_ne_zero ((poisson_mass hε).symm.trans (integral_undef hi))

theorem poisson_mass_left (hε : 0 < ε) (x : ℝ) (U : Set ℝ) :
    (∫ s in U, poisson ε (x - s)) ≤ π := by
  have hi := (poisson_integrable hε).comp_sub_left x
  calc
    _ ≤ ∫ s, poisson ε (x - s) :=
      integral_mono_measure Measure.restrict_le_self
        (.of_forall fun _ => poisson_nonneg hε _) hi
    _ = π := by rw [integral_sub_left_eq_self, poisson_mass hε]

theorem poisson_mass_right (hε : 0 < ε) (s : ℝ) (U : Set ℝ) :
    (∫ x in U, poisson ε (x - s)) ≤ π := by
  have he (x : ℝ) : (s - x) ^ 2 = (x - s) ^ 2 := by ring
  simpa only [poisson, he] using poisson_mass_left hε s U

theorem cauchy_im (hb : IntegrableOn b (Ioo (-R) R)) (hε : 0 < ε) (x : ℝ) :
    -(cauchy R b (point x ε)).im = ∫ s in Ioo (-R) R, b s * poisson ε (x - s) := by
  have hi := cauchy_integrable hb (z := point x ε) (by simpa using hε)
  have he : (cauchy R b (point x ε)).im =
      ∫ s in Ioo (-R) R, ((b s : ℂ) / (point x ε - s)).im := (integral_im hi).symm
  rw [he, ← integral_neg]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s _
  simp only [poisson, Complex.div_im, Complex.normSq_apply, Complex.ofReal_im, Complex.ofReal_re,
    Complex.sub_im, Complex.sub_re, point_im, point_re, sub_zero, zero_mul, zero_div]
  ring

theorem cauchy_re (hb : IntegrableOn b (Ioo (-R) R)) (hε : 0 < ε) (x : ℝ) :
    (cauchy R b (point x ε)).re = π * regularized R b ε x := by
  have hi := cauchy_integrable hb (z := point x ε) (by simpa using hε)
  have he : (cauchy R b (point x ε)).re =
      ∫ s in Ioo (-R) R, ((b s : ℂ) / (point x ε - s)).re := (integral_re hi).symm
  rw [he, regularized, ← mul_assoc, mul_one_div_cancel Real.pi_ne_zero, one_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s _
  simp only [oddKernel, Complex.div_re, Complex.normSq_apply, Complex.ofReal_im, Complex.ofReal_re,
    Complex.sub_im, Complex.sub_re, point_im, point_re, sub_zero, zero_mul, zero_div]
  ring

theorem fourth_integrable {μ : Measure ℝ} (hb : MemLp b 4 μ) :
    Integrable (fun x => b x ^ 4) μ := by
  have hi := hb.integrable_norm_rpow (by norm_num) (by simp)
  rw [show (4 : ENNReal).toReal = ((4 : ℕ) : ℝ) by norm_num] at hi
  simpa [Real.norm_eq_abs, Even.pow_abs (by norm_num : Even (4 : ℕ))] using hi

/-- The tangent-line inequality for the fourth power under the subprobability
measure obtained by dividing the Poisson kernel by π. -/
theorem im_fourth_le (hb : MemLp b 4 (volume.restrict (Ioo (-R) R)))
    (hε : 0 < ε) (x : ℝ) :
    (cauchy R b (point x ε)).im ^ 4 ≤
      π ^ 3 * ∫ s in Ioo (-R) R, b s ^ 4 * poisson ε (x - s) := by
  let y := -(cauchy R b (point x ε)).im / π
  let P := fun s => poisson ε (x - s)
  have hi : IntegrableOn b (Ioo (-R) R) := hb.integrable (by norm_num)
  have hp : IntegrableOn P (Ioo (-R) R) := ((poisson_integrable hε).comp_sub_left x).integrableOn
  have hm : AEStronglyMeasurable P (volume.restrict (Ioo (-R) R)) :=
    ((poisson_continuous hε).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hi₁ := hi.mul_bdd hm (.of_forall fun _ => poisson_bound hε _)
  have hi₂ := (fourth_integrable hb).mul_bdd hm (.of_forall fun _ => poisson_bound hε _)
  have he : (∫ s in Ioo (-R) R, b s * P s) = π * y := by
    unfold y
    rw [mul_div_cancel₀ _ Real.pi_ne_zero]
    exact (cauchy_im hi hε x).symm
  have ht := integral_mono (hi₁.const_mul (4 * y ^ 3))
    (hi₂.add (hp.const_mul (3 * y ^ 4))) (by
      intro s
      change 4 * y ^ 3 * (b s * P s) ≤ b s ^ 4 * P s + 3 * y ^ 4 * P s
      have hpos : 0 ≤ P s := poisson_nonneg hε _
      have e : 0 ≤ (b s - y) ^ 2 * ((b s + y) ^ 2 + 2 * y ^ 2) * P s := by positivity
      linarith only [e])
  simp only [Pi.add_apply] at ht
  rw [integral_add hi₂ (hp.const_mul _), integral_const_mul, integral_const_mul, he] at ht
  have hpm : (∫ s in Ioo (-R) R, P s) ≤ π := poisson_mass_left hε _ _
  have hle : π * y ^ 4 ≤ ∫ s in Ioo (-R) R, b s ^ 4 * P s := by
    linarith only [ht, mul_le_mul_of_nonneg_left hpm (show 0 ≤ 3 * y ^ 4 by positivity)]
  have hfinal := mul_le_mul_of_nonneg_left hle (show 0 ≤ π ^ 3 by positivity)
  apply le_trans _ hfinal
  unfold y
  have := Real.pi_ne_zero
  field_simp
  exact le_of_eq (by ring)

/-- Integrate the positive majorant in the other order. -/
theorem im_fourth_integral (hb : MemLp b 4 (volume.restrict (Ioo (-R) R)))
    (hε : 0 < ε) (a : ℝ) :
    (∫ x in Ioc (-a) a, (cauchy R b (point x ε)).im ^ 4) ≤
      π ^ 3 * ∫ s in Ioo (-R) R, b s ^ 4 * π := by
  let F (x s : ℝ) := b s ^ 4 * poisson ε (x - s)
  have hi₁ : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioc (-a) a) := integrableOn_const (by simp)
  have hi₂ := fourth_integrable hb
  have hc : Continuous (fun p : ℝ × ℝ => poisson ε (p.1 - p.2)) :=
    (poisson_continuous hε).comp (continuous_fst.sub continuous_snd)
  have hi : Integrable (Function.uncurry F)
      ((volume.restrict (Ioc (-a) a)).prod (volume.restrict (Ioo (-R) R))) := by
    change Integrable (fun p : ℝ × ℝ => b p.2 ^ 4 * poisson ε (p.1 - p.2)) _
    simpa only [one_mul] using
      (hi₁.mul_prod hi₂).mul_bdd hc.aestronglyMeasurable (.of_forall fun _ => poisson_bound hε _)
  have him : Continuous (fun x => (cauchy R b (point x ε)).im ^ 4) :=
    (Complex.continuous_im.comp (cauchy_continuous (hb.integrable (by norm_num)) hε)).pow _
  refine (integral_mono (him.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (hi.integral_prod_left.const_mul (π ^ 3)) (im_fourth_le hb hε)).trans ?_
  simp only [Function.uncurry, integral_const_mul]
  rw [integral_integral_swap hi]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply integral_mono hi.integral_prod_right (hi₂.mul_const _)
  intro s
  change (∫ x in Ioc (-a) a, b s ^ 4 * poisson ε (x - s)) ≤ _
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (poisson_mass_right hε s _) (by positivity)

end Stacks.Even
end
