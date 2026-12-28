-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis

@[expose] public section

noncomputable section

open Real MeasureTheory Set

namespace Stacks.Scalar

/-- The quartic majorant in the square root of the displacement. -/
def D (z : ℝ) : ℝ := 9.55 - 5 * z - 0.87 * z ^ 2 + 0.101 * z ^ 4

/-- The difference after clearing the two denominators. -/
def P (z : ℝ) : ℝ :=
  z * (5.5192 * z ^ 4 + 0.584) - D z * (z ^ 8 + 0.556 * z ^ 4 + 0.028)

/- Exact Bernstein certificates, with w running from zero to one on each half.
   Retaining the binomial factors makes the scaled coefficients integral. -/

set_option maxHeartbeats 1000000 in
theorem P_left {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1) :
    0 < P (1 / 2 + w / 2) := by
  have h : 0 ≤ 1 - w := sub_nonneg.mpr hw'
  have he : 4096000000 * P (1 / 2 + w / 2) =
      35329656 * (1 - w) ^ 12 +
      1177702592 * w ^ 1 * (1 - w) ^ 11 +
      10861442560 * w ^ 2 * (1 - w) ^ 10 +
      52563578112 * w ^ 3 * (1 - w) ^ 9 +
      160517772480 * w ^ 4 * (1 - w) ^ 8 +
      333043605504 * w ^ 5 * (1 - w) ^ 7 +
      482424104448 * w ^ 6 * (1 - w) ^ 6 +
      488127363072 * w ^ 7 * (1 - w) ^ 5 +
      338131854336 * w ^ 8 * (1 - w) ^ 4 +
      153741664256 * w ^ 9 * (1 - w) ^ 3 +
      42726612992 * w ^ 10 * (1 - w) ^ 2 +
      6510641152 * w ^ 11 * (1 - w) ^ 1 +
      467337216 * w ^ 12 := by
    unfold P D
    ring
  apply pos_of_mul_pos_right (a := (4096000000 : ℝ)) _ (by norm_num)
  rw [he]
  rcases hw.eq_or_lt with rfl | hpos
  · norm_num
  · positivity

set_option maxHeartbeats 1000000 in
theorem P_right {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1) :
    0 < P (1 + w / 2) := by
  have h : 0 ≤ 1 - w := sub_nonneg.mpr hw'
  have he : 4096000000 * P (1 + w / 2) =
      467337216 * (1 - w) ^ 12 +
      4705452032 * w ^ 1 * (1 - w) ^ 11 +
      22869532672 * w ^ 2 * (1 - w) ^ 10 +
      90963042304 * w ^ 3 * (1 - w) ^ 9 +
      368836666368 * w ^ 4 * (1 - w) ^ 8 +
      1268740245504 * w ^ 5 * (1 - w) ^ 7 +
      3149564794368 * w ^ 6 * (1 - w) ^ 6 +
      5410769946624 * w ^ 7 * (1 - w) ^ 5 +
      6378321263808 * w ^ 8 * (1 - w) ^ 4 +
      5075621009664 * w ^ 9 * (1 - w) ^ 3 +
      2610754468352 * w ^ 10 * (1 - w) ^ 2 +
      784855204672 * w ^ 11 * (1 - w) ^ 1 +
      104840737016 * w ^ 12 := by
    unfold P D
    ring
  apply pos_of_mul_pos_right (a := (4096000000 : ℝ)) _ (by norm_num)
  rw [he]
  rcases hw.eq_or_lt with rfl | hpos
  · norm_num
  · positivity

theorem P_pos {z : ℝ} (ha : 1/2 ≤ z) (hb : z ≤ 3/2) : 0 < P z := by
  rcases le_total z 1 with h | h
  · simpa only [show 1/2 + (2*z-1)/2 = z by ring] using
      P_left (w := 2*z-1) (by linarith) (by linarith)
  · simpa only [show 1 + (2*z-2)/2 = z by ring] using
      P_right (w := 2*z-2) (by linarith) (by linarith)

/-- The right hand side with the pushforward and the point mass written out.
The argument v is the square of the displacement. -/
def mixture (v : ℝ) : ℝ :=
  (∫ u : ℝ in (0 : ℝ)..(3/5), 8.6 * u^2 * (v / (v + u^4))) + 4.9 * v / (v + 1/2)

theorem density_integrable {v : ℝ} (hv : 0 < v) :
    IntervalIntegrable (fun u : ℝ => 8.6 * u^2 * (v / (v + u^4))) volume 0 (3/5) := by
  apply Continuous.intervalIntegrable
  have hd (u : ℝ) : v + u ^ 4 ≠ 0 := by positivity
  fun_prop (disch := exact hd _)

theorem mixture_mono {v w : ℝ} (hv : 0 < v) (h : v ≤ w) : mixture v ≤ mixture w := by
  have hw := hv.trans_le h
  unfold mixture
  apply add_le_add
  · apply intervalIntegral.integral_mono_on (by norm_num) (density_integrable hv)
      (density_integrable hw)
    intro u _
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ u ^ 4 by positivity)]
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith

/-- Integrate the supporting line at 0.056. Its slope times the centered first
moment is positive, because the exact normalized mean is smaller. -/
theorem density_lower {v : ℝ} (hv : 0 < v) :
    0.6192 * v / (v + 0.056) ≤
      ∫ u : ℝ in (0 : ℝ)..(3/5), 8.6 * u^2 * (v / (v + u^4)) := by
  let L := fun u : ℝ => 8.6 * u^2 * (v * (v + 2*0.056 - u^4) / (v + 0.056)^2)
  let F := fun u : ℝ => 8.6 * v / (v + 0.056)^2 *
    ((v + 2*0.056) * (u^3 / 3) - u^7 / 7)
  have hL : IntervalIntegrable L volume 0 (3/5) := by
    apply Continuous.intervalIntegrable
    unfold L
    fun_prop
  have intL : (∫ u in (0:ℝ)..(3/5), L u) = F (3/5) - F 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hL
    intro u _
    have hu := hasDerivAt_id' u
    convert (((((hu.pow 3).div_const 3).const_mul (v + 2*0.056)).sub
      ((hu.pow 7).div_const 7)).const_mul (8.6 * v / (v + 0.056)^2)) using 1
    unfold L
    ring
  refine le_trans ?_ (intervalIntegral.integral_mono_on (by norm_num) hL
    (density_integrable hv) ?_)
  · rw [intL]
    unfold F
    field_simp
    linarith
  · intro u _
    dsimp [L]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_nonneg hv.le (sq_nonneg (u^4 - 0.056))]

theorem large_bound {z : ℝ} (ha : 1/2 ≤ z) (hb : z ≤ 3/2) :
    z^3 * D z ≤ mixture (z^4) := by
  have hz : 0 < z := by linarith
  refine le_trans ?_ (add_le_add_left (density_lower (v := z^4) (by positivity))
    (4.9 * z^4 / (z^4 + 1/2)))
  have h := P_pos ha hb
  unfold P at h
  field_simp
  linarith

end Stacks.Scalar

