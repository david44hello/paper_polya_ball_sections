-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis

@[expose] public noncomputable section

namespace Stacks.Short

open MeasureTheory Set Filter Topology Real

-- Use arbitrary fixed windows for the O(q^d) remainder.

private theorem small_mul_bounded {f g : ℕ → ℝ} {C : ℝ}
    (hf : Tendsto f atTop (𝓝 0)) (hg : ∀ᶠ j in atTop, |g j| ≤ C) :
    Tendsto (fun j => f j * g j) atTop (𝓝 0) := by
  apply hf.zero_mul_isBoundedUnder_le
  apply isBoundedUnder_of_eventually_le (a := C)
  simpa only [Function.comp_apply, norm_eq_abs] using hg

/- Pair the two halves of the window before taking limits. The scale p will be q^(d-1). -/

private def paired (x p : ℝ) (N : ℝ → ℝ) (s : ℝ) :=
  (2 * (x+s) * N (x+s) + 2 * (x-s) * N (x-s) - 4*x*N x) / (2*x*p)

private theorem paired_split {x p : ℝ} (hx : 0 < x) (hp : 0 < p) (N : ℝ → ℝ) (s : ℝ) :
    paired x p N s = (N (x+s) + N (x-s) - 2*N x)/p +
      s/x * ((N (x+s) - N x)/p - (N (x-s) - N x)/p) := by
  unfold paired
  field_simp
  ring

private theorem paired_integrable {N : ℝ → ℝ} (hi : LocallyIntegrable N volume) (x L : ℝ) :
    IntervalIntegrable (fun s => 2 * (x+s) * N (x+s)) volume 0 L ∧
    IntervalIntegrable (fun s => 2 * (x-s) * N (x-s)) volume 0 L := by
  have h : ∀ a b, IntervalIntegrable (fun t => 2*t*N t) volume a b := fun a b =>
    ((hi.continuous_mul (g := fun t => 2*t) (by fun_prop)).integrableOn_isCompact
      isCompact_uIcc).intervalIntegrable
  constructor
  · simpa using (h x (x+L)).comp_add_left x
  · simpa using (h x (x-L)).comp_sub_left x

private theorem paired_integral {N R : ℝ → ℝ} (hi : LocallyIntegrable N volume)
    (hR : ∀ a b : ℝ, 0 < a → a < b → R b - R a = ∫ t in Ioc a b, 2*t*N t)
    {x L : ℝ} (hL : 0 < L) (hx : L < x) (p : ℝ) :
    (∫ s in Ioc (0 : ℝ) L, paired x p N s) =
      (R (x+L) - R (x-L) - 4*L*x*N x) / (2*x*p) := by
  obtain ⟨ha, hb⟩ := paired_integrable hi x L
  have ha' : x < x+L := by linarith
  have hb' : x-L < x := by linarith
  unfold paired
  rw [← intervalIntegral.integral_of_le hL.le, intervalIntegral.integral_div,
    intervalIntegral.integral_sub (ha.add hb) intervalIntegrable_const,
    intervalIntegral.integral_add ha hb, intervalIntegral.integral_const,
    intervalIntegral.integral_comp_add_left (fun t => 2*t*N t) x,
    intervalIntegral.integral_comp_sub_left (fun t => 2*t*N t) x, add_zero, sub_zero,
    intervalIntegral.integral_of_le ha'.le, intervalIntegral.integral_of_le hb'.le,
    ← hR x (x+L) (hL.trans hx) ha', ← hR (x-L) x (sub_pos.mpr hx) hb', sub_zero, smul_eq_mul]
  ring

private theorem increment_bounds {x p C s L : ℝ} {N : ℝ → ℝ}
    (hc : ∀ u : ℝ, |u| ≤ L → |(N (x+u) - N x)/p| ≤ C) (hs : s ∈ Ioc (0 : ℝ) L) :
    |(N (x+s) + N (x-s) - 2*N x)/p| ≤ 2*C ∧
    |(N (x+s) - N x)/p - (N (x-s) - N x)/p| ≤ 2*C := by
  have h : |s| ≤ L := (abs_of_pos hs.1).trans_le hs.2
  have ha := hc s h
  have hb := hc (-s) (by rwa [abs_neg])
  rw [← sub_eq_add_neg] at hb
  constructor
  · rw [show (N (x+s) + N (x-s) - 2*N x)/p =
        (N (x+s) - N x)/p + (N (x-s) - N x)/p by ring, two_mul]
    exact (abs_add_le _ _).trans (add_le_add ha hb)
  · rw [two_mul]
    exact (abs_sub _ _).trans (add_le_add ha hb)

private theorem paired_limit {q p : ℕ → ℝ} {N : ℕ → ℝ → ℝ} {C L : ℝ} (hL : 0 < L)
    (hq : Tendsto q atTop atTop) (hp : ∀ᶠ j in atTop, 0 < p j)
    (hi : ∀ j, LocallyIntegrable (N j) volume)
    (hc : ∀ᶠ j in atTop, ∀ u : ℝ, |u| ≤ L → |(N j (q j+u) - N j (q j))/p j| ≤ C)
    (hs : ∀ s : ℝ, Tendsto (fun j =>
      (N j (q j+s) + N j (q j-s) - 2*N j (q j))/p j) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ s in Ioc (0 : ℝ) L, paired (q j) (p j) (N j) s) atTop (𝓝 0) := by
  conv_rhs => rw [← integral_zero ℝ ℝ (μ := volume.restrict (Ioc (0 : ℝ) L))]
  refine tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict (Ioc (0 : ℝ) L)) (F := fun j => paired (q j) (p j) (N j))
    (f := fun _ => (0 : ℝ)) (fun _ => 4*C) ?_ ?_
    (integrable_const _) ?_
  · refine Eventually.of_forall fun j => ?_
    obtain ⟨ha, hb⟩ := paired_integrable (hi j) (q j) L
    have h : IntervalIntegrable (paired (q j) (p j) (N j)) volume 0 L :=
      ((ha.add hb).sub intervalIntegrable_const).div_const _
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le).mp h).aestronglyMeasurable
  · filter_upwards [hc, hq.eventually (eventually_gt_atTop L), hp] with j hj hqj hpj
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s h
    have hq0 : 0 < q j := hL.trans hqj
    obtain ⟨ha, hb⟩ := increment_bounds hj h
    have ht : |s / q j| ≤ 1 := by
      rw [abs_of_pos (div_pos h.1 hq0), div_le_one hq0]
      exact h.2.trans hqj.le
    rw [norm_eq_abs, paired_split hq0 hpj]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, show 4*C = 2*C + 1*(2*C) by ring]
    exact add_le_add ha (mul_le_mul ht hb (abs_nonneg _) zero_le_one)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s h
    have hdiff : ∀ᶠ j in atTop,
        |(N j (q j+s) - N j (q j))/p j - (N j (q j-s) - N j (q j))/p j| ≤ 2*C :=
      hc.mono fun _ hj => (increment_bounds hj h).2
    have ht := (hs s).add (small_mul_bounded (hq.const_div_atTop s) hdiff)
    rw [zero_add] at ht
    refine ht.congr' ?_
    filter_upwards [hq.eventually (eventually_gt_atTop 0), hp] with j hqj hpj
    exact (paired_split hqj hpj (N j) s).symm

/- The quadratic remainder has a continuous coefficient. Its values at L/q and -L/q
converge to the same limit, which cancels in the central difference. -/

private theorem power_expansion (m : ℕ) :
    ∃ g : ℝ → ℝ, Continuous g ∧ ∀ t : ℝ, (1+t)^m = 1 + m*t + t^2*g t := by
  induction m with
  | zero => exact ⟨fun _ => 0, continuous_const, by simp⟩
  | succ m ih =>
    obtain ⟨g, hg, he⟩ := ih
    refine ⟨fun t => m + (1+t)*g t, by fun_prop, fun t => ?_⟩
    rw [pow_succ, he, Nat.cast_succ]
    ring

private theorem central_power {q : ℕ → ℝ} (hq : Tendsto q atTop atTop) (L : ℝ) (m : ℕ) :
    Tendsto (fun j => ((q j+L)^(m+2) - (q j-L)^(m+2) -
      2*L*((m+2 : ℕ) : ℝ)*q j^(m+1)) / q j^m) atTop (𝓝 0) := by
  obtain ⟨g, hg, he⟩ := power_expansion (m+2)
  have ht := hq.const_div_atTop L
  have ht' : Tendsto (fun j => -(L / q j)) atTop (𝓝 0) := by simpa using ht.neg
  have h := (hg.continuousAt.tendsto.comp ht).sub (hg.continuousAt.tendsto.comp ht')
  rw [sub_self] at h
  have h' := h.const_mul (L^2)
  rw [mul_zero] at h'
  refine h'.congr' ?_
  filter_upwards [hq.eventually (eventually_gt_atTop 0)] with j hj
  simp only [Function.comp_apply]
  rw [show q j + L = q j * (1 + L / q j) by field_simp,
    show q j - L = q j * (1 + -(L / q j)) by rw [sub_eq_add_neg]; field_simp,
    mul_pow, mul_pow, he, he, pow_add (q j) m 2, pow_succ (q j) m]
  field_simp
  ring

private def slopeModel (d : ℕ) (v w x : ℝ) : ℝ :=
  2/((d:ℝ)+2)*v*x^(d+2) - 2/((d:ℝ)+1)*w*x^(d+1)

private theorem model_limit {d : ℕ} (hd : 2 ≤ d) {q V W : ℕ → ℝ}
    (hq : Tendsto q atTop atTop) (hb : ∃ C : ℝ, ∀ j, |V j| ≤ C ∧ |W j| ≤ C) (L : ℝ) :
    Tendsto (fun j => (slopeModel d (V j) (W j) (q j+L) - slopeModel d (V j) (W j) (q j-L) -
      4*L*q j*(V j*q j^d - W j*q j^(d-1))) / (2*q j*q j^(d-1))) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hb
  have hv := (small_mul_bounded (g := V) (C := C) (central_power hq L d)
    (.of_forall fun j => (hC j).1)).div_const ((d:ℝ)+2)
  have hw := (small_mul_bounded (g := W) (C := C) ((central_power hq L (d-1)).div_atTop hq)
    (.of_forall fun j => (hC j).2)).div_const ((d:ℝ)+1)
  rw [show d-1+2 = d+1 by omega, show d-1+1 = d by omega] at hw
  have h := hv.sub hw
  simp only [zero_div, sub_zero, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at h
  refine h.congr' ?_
  filter_upwards [hq.eventually (eventually_gt_atTop 0)] with j hj
  unfold slopeModel
  rw [pow_succ (q j) d, show q j^d = q j^(d-1)*q j by rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
  field_simp
  ring

/- Keep the factor 2L on the count error. In this normalization the two
endpoint remainders together cost at most K, independently of L. -/
private theorem recover_count {x p L K ε n a b r₁ r₂ m₁ m₂ : ℝ}
    (hx : 0 < x) (hp : 0 < p) (hL : 0 < L) (hK : K < L*ε)
    (hsmall : |(m₁ - m₂ - 4*L*x*(a-b))/(2*x*p) - (r₁ - r₂ - 4*L*x*n)/(2*x*p)| < K)
    (h₁ : |r₁-m₁| ≤ K*(x*p)) (h₂ : |r₂-m₂| ≤ K*(x*p)) :
    |(n - a + b)/p| < ε := by
  have hr : |((r₁-m₁) - (r₂-m₂))/(2*x*p)| ≤ K := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2*x*p), div_le_iff₀ (by positivity)]
    refine (abs_sub _ _).trans ?_
    linarith only [h₁, h₂]
  apply (mul_lt_mul_iff_right₀ (by positivity : 0 < 2*L)).mp
  calc
    2*L * |(n - a + b)/p| = |2*L * ((n - a + b)/p)| := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2*L)]
    _ = |((m₁ - m₂ - 4*L*x*(a-b))/(2*x*p) - (r₁ - r₂ - 4*L*x*n)/(2*x*p)) +
        ((r₁-m₁) - (r₂-m₂))/(2*x*p)| := by
      congr 1
      field_simp
      ring
    _ < K + K := (abs_add_le _ _).trans_lt (add_lt_add_of_lt_of_le hsmall hr)
    _ < 2*L*ε := by linarith only [hK]

/-- Local symmetry of normalized count increments recovers the sharp two-term slope
from the Riesz mean. The window is chosen before taking the limit in j, so the
thresholds in the hypotheses may depend on its width. -/
theorem sharp_slope {d : ℕ} (hd : 2 ≤ d) {q V W : ℕ → ℝ} {N R : ℕ → ℝ → ℝ}
    (hq : Tendsto q atTop atTop)
    (hb : ∃ C : ℝ, ∀ j, |V j| ≤ C ∧ |W j| ≤ C)
    (hi : ∀ j, LocallyIntegrable (N j) volume)
    (hR : ∀ j, ∀ a b : ℝ, 0 < a → a < b →
      R j b - R j a = ∫ t in Ioc a b, 2*t*N j t)
    (hr : ∃ K : ℝ, 0 < K ∧ ∀ L : ℝ, ∀ᶠ j in atTop,
      |R j (q j+L) - (2/((d:ℝ)+2)*V j*(q j+L)^(d+2) -
        2/((d:ℝ)+1)*W j*(q j+L)^(d+1))| ≤ K*(q j)^d)
    (hν : ∀ L : ℝ, 0 < L → ∃ C : ℝ, ∀ᶠ j in atTop, ∀ s : ℝ, |s| ≤ L →
      |(N j (q j+s) - N j (q j))/q j^(d-1)| ≤ C)
    (hs : ∀ s : ℝ, Tendsto (fun j => (N j (q j+s) + N j (q j-s) - 2*N j (q j))/q j^(d-1)) atTop (𝓝 0)) :
    Tendsto (fun j => (N j (q j) - V j*q j^d + W j*q j^(d-1))/q j^(d-1)) atTop (𝓝 0) := by
  have hp : ∀ᶠ j in atTop, 0 < q j^(d-1) :=
    (hq.eventually (eventually_gt_atTop 0)).mono fun j hj => pow_pos hj _
  obtain ⟨K, hK, hrem⟩ := hr
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨L, hKL⟩ := exists_gt (K / ε)
  have hL := (div_pos hK hε).trans hKL
  obtain ⟨C, hC⟩ := hν L hL
  have hcount := paired_limit (p := fun j => q j^(d-1)) hL hq hp hi hC hs
  have h := (model_limit hd hq hb L).sub hcount
  rw [sub_zero] at h
  filter_upwards [hq.eventually (eventually_gt_atTop L), hp, Metric.tendsto_nhds.mp h K hK,
    hrem L, hrem (-L)] with j hj hpj hsmall h₁ h₂
  rw [Real.dist_eq, sub_zero, paired_integral (hi j) (hR j) hL hj] at hsmall
  rw [Real.dist_eq, sub_zero]
  rw [← sub_eq_add_neg] at h₂
  have hpow : q j^d = q j * q j^(d-1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  rw [hpow] at h₁ h₂
  exact recover_count (hL.trans hj) hpj hL ((div_lt_iff₀ hε).mp hKL) hsmall h₁ h₂

end Stacks.Short
