-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.ScalarAngle

@[expose] public section

noncomputable section

open Real MeasureTheory Set

namespace Stacks.Scalar

/-! The one-dimensional Fourier integrals in Lemma B3.2.
Real.sqrt already vanishes on nonpositive inputs. -/

def f (p : ℝ) : ℝ := √(1 - p^2)

def kernel (x p : ℝ) : ℝ := (f (p+x) - f p)^2 / √|1-p^2|

def Iminus (x : ℝ) : ℝ := ∫ p in {p : ℝ | |p| < 1}, kernel x p

def Iplus (x : ℝ) : ℝ := ∫ p in {p : ℝ | 1 < |p|}, kernel x p

def Izero (x : ℝ) : ℝ := ∫ p in {p : ℝ | 1 < |p+x|}, f p

def W (x : ℝ) : ℝ := 5/2*Iminus x - 3/2*Izero x + (5*π/(3*√2))*Iplus x

/-- A primitive of the semicircle. -/
def segment (p : ℝ) : ℝ := (p * f p + arcsin p) / 2

/-- Primitive of the kernel on the overlap of the two unit intervals. -/
def overlap (x p : ℝ) : ℝ :=
  2 * segment p - 2 * segment (p+x) + 2*x*f p - x^2 * arcsin p

theorem f_continuous : Continuous f := by unfold f; fun_prop

theorem f_left {p : ℝ} (hp : p ≤ -1) : f p = 0 :=
  sqrt_eq_zero_of_nonpos (by nlinarith)

theorem f_right {p : ℝ} (hp : 1 ≤ p) : f p = 0 :=
  sqrt_eq_zero_of_nonpos (by nlinarith)

theorem f_rad_pos {p : ℝ} (hp : p ∈ Ioo (-1:ℝ) 1) : 0 < 1-p^2 := by
  nlinarith [hp.1, hp.2]

theorem f_sq {p : ℝ} (hp : p ∈ Ioo (-1:ℝ) 1) : (f p)^2 = 1-p^2 :=
  sq_sqrt (f_rad_pos hp).le

theorem f_pos {p : ℝ} (hp : p ∈ Ioo (-1:ℝ) 1) : 0 < f p :=
  sqrt_pos.mpr (f_rad_pos hp)

theorem f_deriv {p : ℝ} (hp : p ∈ Ioo (-1:ℝ) 1) :
    HasDerivAt f (-p / f p) p := by
  unfold f
  convert (((hasDerivAt_id' p).pow 2).const_sub 1).sqrt (f_rad_pos hp).ne' using 1
  dsimp only [Pi.pow_apply]
  ring

theorem segment_deriv {p : ℝ} (hp : p ∈ Ioo (-1:ℝ) 1) :
    HasDerivAt segment (f p) p := by
  have ha : HasDerivAt arcsin (1 / f p) p := hasDerivAt_arcsin hp.1.ne' hp.2.ne
  have hf := f_pos hp
  unfold segment
  convert (((hasDerivAt_id' p).mul (f_deriv hp)).add ha).div_const 2 using 1
  field_simp
  linarith [f_sq hp]

theorem overlap_deriv {p x : ℝ} (hp : p ∈ Ioo (-1:ℝ) 1)
    (hq : p+x ∈ Ioo (-1:ℝ) 1) :
    HasDerivAt (overlap x) (kernel x p) p := by
  have ha : HasDerivAt arcsin (1 / f p) p := hasDerivAt_arcsin hp.1.ne' hp.2.ne
  have hf := f_pos hp
  have hs : HasDerivAt (fun u => segment (u+x)) (f (p+x)) p := by
    simpa only [Function.comp_def, mul_one] using
      (segment_deriv hq).comp p ((hasDerivAt_id' p).add_const x)
  have he : √|1-p^2| = f p := by rw [abs_of_pos (f_rad_pos hp)]; rfl
  unfold overlap kernel
  rw [he]
  convert ((((segment_deriv hp).const_mul 2).sub (hs.const_mul 2)).add
    ((f_deriv hp).const_mul (2*x))).sub (ha.const_mul (x^2)) using 1
  field_simp
  linarith [f_sq hp, f_sq hq]

theorem kernel_right {p x : ℝ} (hp : p ∈ Ioo (-1:ℝ) 1) (hx : 1 ≤ p+x) :
    kernel x p = f p := by
  have he : √|1-p^2| = f p := by rw [abs_of_pos (f_rad_pos hp)]; rfl
  unfold kernel
  rw [he, f_right hx, zero_sub, neg_sq, sq, mul_div_cancel_right₀ _ (f_pos hp).ne']

theorem segment_continuous : Continuous segment := by
  unfold segment f
  fun_prop

theorem overlap_continuous (x : ℝ) : Continuous (overlap x) := by
  unfold overlap segment f
  fun_prop

theorem semicircle_int {a b : ℝ} (ha : -1 ≤ a) (hb : b ≤ 1) (h : a ≤ b) :
    (∫ p in a..b, f p) = segment b - segment a := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h
    segment_continuous.continuousOn _ (f_continuous.intervalIntegrable _ _)
  exact fun _ hp => segment_deriv ⟨ha.trans_lt hp.1, hp.2.trans_le hb⟩

theorem Izero_eq {x : ℝ} (hx : 0 ≤ x) :
    Izero x = segment 1 - segment (max (-1) (1-x)) := by
  let a := max (-1:ℝ) (1-x)
  have ha : a ≤ 1 := max_le (by norm_num) (by linarith)
  rw [← semicircle_int (le_max_left _ _) le_rfl ha,
    intervalIntegral.integral_of_le ha, integral_Ioc_eq_integral_Ioo]
  unfold Izero
  rw [← integral_indicator (measurableSet_lt measurable_const (by fun_prop)),
    ← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  filter_upwards with p
  by_cases h : p ∈ Ioo (-1:ℝ) 1
  · have he : p ∈ {p : ℝ | 1 < |p+x|} ↔ p ∈ Ioo a 1 := by
      simp only [mem_ofPred_eq, lt_abs, mem_Ioo, a, max_lt_iff]
      constructor
      · rintro (h₁ | h₁) <;> exact ⟨⟨h.1, by linarith [h.1]⟩, h.2⟩
      · exact fun hp => Or.inl (by linarith [hp.1.2])
    by_cases ha' : p ∈ Ioo a 1
    · rw [indicator_of_mem (he.mpr ha'), indicator_of_mem ha']
    · rw [indicator_of_notMem (mt he.mp ha'), indicator_of_notMem ha']
  · have he : f p = 0 := by
      simp only [mem_Ioo, not_and_or, not_lt] at h
      exact h.elim f_left f_right
    simp [indicator, he]

theorem Iminus_interval (x : ℝ) : Iminus x = ∫ p in (-1:ℝ)..1, kernel x p := by
  rw [intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1), integral_Ioc_eq_integral_Ioo]
  simp only [Iminus, abs_lt, Ioo]

theorem Iminus_eq {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 2) :
    Iminus x = overlap x (1-x) - overlap x (-1) + (segment 1 - segment (1-x)) := by
  have ha : -1 ≤ 1-x := by linarith
  have hb : 1-x ≤ 1 := by linarith
  have h₁ : ∀ p ∈ Ioo (-1:ℝ) (1-x), HasDerivAt (overlap x) (kernel x p) p := by
    intro p hp
    exact overlap_deriv ⟨hp.1, hp.2.trans_le hb⟩
      ⟨by linarith [hp.1], by linarith [hp.2]⟩
  have h₂ : ∀ p ∈ Ioo (1-x) 1, HasDerivAt segment (kernel x p) p := by
    intro p hp
    have h : p ∈ Ioo (-1:ℝ) 1 := ⟨ha.trans_lt hp.1, hp.2⟩
    rw [kernel_right h (by linarith [hp.1])]
    exact segment_deriv h
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le ha).2
    (intervalIntegral.integrableOn_deriv_of_nonneg (overlap_continuous x).continuousOn
      h₁ (by intros; unfold kernel; positivity))
  have hj := (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).2
    (intervalIntegral.integrableOn_deriv_of_nonneg segment_continuous.continuousOn
      h₂ (by intros; unfold kernel; positivity))
  rw [Iminus_interval, ← intervalIntegral.integral_add_adjacent_intervals hi hj,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha
      (overlap_continuous x).continuousOn h₁ hi,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb segment_continuous.continuousOn h₂ hj]

theorem inside_constant {x : ℝ} (hx : 2 ≤ x) :
    Iminus x = Iminus 2 ∧ Izero x = Izero 2 := by
  constructor
  · unfold Iminus
    apply setIntegral_congr_fun (measurableSet_lt (by fun_prop) measurable_const)
    intro p hp
    have h : p ∈ Ioo (-1:ℝ) 1 := abs_lt.mp hp
    rw [kernel_right h (by linarith [h.1]), kernel_right h (by linarith [h.1])]
  · rw [Izero_eq (by linarith : 0 ≤ x), Izero_eq (by norm_num : (0:ℝ) ≤ 2),
      max_eq_left (by linarith : 1-x ≤ -1)]
    norm_num

theorem inside_eval {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 2) :
    5/2*Iminus x - 3/2*Izero x + (5*π/2)*x^2 =
      ((11*x-1)*√(1-(1-x)^2) + (1+5*x^2)*arccos (1-x))/2 := by
  rw [Iminus_eq hx hx', Izero_eq hx, max_eq_right (by linarith : (-1:ℝ) ≤ 1-x)]
  unfold overlap segment
  rw [sub_add_cancel, show -1+x = -(1-x) by ring, arcsin_neg_one, arcsin_neg,
    arcsin_one, f_left le_rfl, f_right le_rfl, arccos_eq_pi_div_two_sub_arcsin]
  unfold f
  rw [neg_sq]
  ring

theorem inside_bound {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 2) :
    5/2*Iminus x - 3/2*Izero x + (5*π/2)*x^2 ≤ √2 * (√x)^3 * Q x :=
  (inside_eval hx hx').trans_le (circular_bound hx hx')

end Stacks.Scalar

