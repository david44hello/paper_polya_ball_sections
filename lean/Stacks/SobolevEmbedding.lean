-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.Regular
public import Stacks.SobolevSquare

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped FourierTransform
namespace Stacks.Sobolev

open scoped InnerProductSpace ComplexConjugate

private theorem sqrt_vector {w : ℝ → ℝ} (hi : Integrable w) (hn : ∀ x, 0 ≤ w x) :
    ∃ u : Lp ℝ 2 (volume : Measure ℝ),
      ⇑u =ᵐ[volume] (fun x => Real.sqrt (w x)) ∧ ‖u‖^2 = ∫ x, w x := by
  have h : MemLp (fun x => Real.sqrt (w x)) 2 volume := by
    apply (memLp_two_iff_integrable_sq
      (Real.continuous_sqrt.comp_aestronglyMeasurable hi.aestronglyMeasurable)).2
    simpa only [Real.sq_sqrt (hn _)] using hi
  refine ⟨h.toLp _, h.coeFn_toLp, ?_⟩
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (hn _)]

private theorem cauchy {z : ℝ → ℂ} {u v : ℝ → ℝ} (hu : Integrable u) (hv : Integrable v)
    (nu : ∀ x, 0 ≤ u x) (nv : ∀ x, 0 ≤ v x)
    (h : ∀ x, ‖z x‖^2 ≤ u x * v x) :
    ‖∫ x, z x‖^2 ≤ (∫ x, u x) * (∫ x, v x) := by
  obtain ⟨a, ha, ea⟩ := sqrt_vector hu nu
  obtain ⟨b, hb, eb⟩ := sqrt_vector hv nv
  have he : ‖∫ x, z x‖ ≤ ⟪a, b⟫_ℝ := by
    rw [L2.inner_def]
    apply norm_integral_le_of_norm_le (L2.integrable_inner a b)
    filter_upwards [ha, hb] with x hx hy
    rw [hx, hy, RCLike.inner_apply', conj_trivial]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (nu _), Real.sq_sqrt (nv _)]
    exact h x
  rw [← ea, ← eb, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (he.trans (real_inner_le_norm a b)) 2

private def reciprocal (x : ℝ) : ℝ := ((1 + |x|)^2)⁻¹

private theorem reciprocal_integrable : Integrable reciprocal := by
  have hi : Integrable (fun x : ℝ => (1 + ‖x‖) ^ (-(2 : ℝ))) :=
    integrable_one_add_norm (by simp)
  unfold reciprocal
  simpa only [Real.norm_eq_abs, Real.rpow_neg (by positivity : 0 ≤ 1 + |(_ : ℝ)|),
    Real.rpow_two] using hi

private theorem reciprocal_bound (x y : ℝ) :
    1 ≤ (1 + |x|) * (1 + |y|) * (reciprocal x + reciprocal y) := by
  unfold reciprocal
  have hx : 0 < 1 + |x| := by positivity
  have hy : 0 < 1 + |y| := by positivity
  field_simp
  nlinarith [sq_nonneg ((1+|x|) - (1+|y|))]

private def energy (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 + |x|) * ‖spectrum f x‖ ^ 2

private theorem weighted_product (f : ℝ → ℝ) (x y : ℝ) :
    ‖spectrum f y * conj (spectrum f x)‖^2 ≤
      energy f x * energy f y * (reciprocal x + reciprocal y) := by
  rw [norm_mul, RCLike.norm_conj]
  calc
    _ ≤ (‖spectrum f y‖ * ‖spectrum f x‖)^2 *
        ((1 + |x|) * (1 + |y|) * (reciprocal x + reciprocal y)) :=
      le_mul_of_one_le_right (sq_nonneg _) (reciprocal_bound x y)
    _ = _ := by unfold energy; ring

/-- Cauchy–Schwarz splits the correlation into an integrable convolution of
the weighted energies and two translates of the reciprocal square weight. -/
theorem embedding (f : ℝ → ℝ) (hi : Integrable f) (h2 : MemLp f 2 volume)
    (hw : Weight 1 f) : MemLp f 4 volume := by
  have he : Integrable (energy f) := by
    unfold energy
    simpa only [Weight, pow_one] using hw
  have hp : Integrable (fun p : ℝ × ℝ => energy f (-p.2) * energy f (p.1 - p.2))
      (volume.prod volume) :=
    he.comp_neg.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) he
  let C := (∫ x, reciprocal x) + ∫ x, reciprocal x
  apply four_of_square h2
  apply (memLp_two_iff_integrable_sq_norm
    (spectrum_continuous h2.integrable_sq).aestronglyMeasurable).2
  refine (hp.integral_prod_left.mul_const C).mono'
    ((spectrum_continuous h2.integrable_sq).norm.pow 2).aestronglyMeasurable ?_
  filter_upwards [hp.prod_right_ae] with k hk
  have h₁ : Integrable (fun x => reciprocal (-x)) := reciprocal_integrable.comp_neg
  have h₂ : Integrable (fun x => reciprocal (k-x)) := reciprocal_integrable.comp_sub_left k
  have hc : C = ∫ x, reciprocal (-x) + reciprocal (k-x) := by
    rw [integral_add h₁ h₂, integral_neg_eq_self reciprocal volume,
      integral_sub_left_eq_self reciprocal volume k]
  rw [Real.norm_of_nonneg (by positivity), square_transform hi h2, hc]
  apply cauchy hk (h₁.add h₂)
  · intro x
    unfold energy
    positivity
  · intro x
    simp only [Pi.add_apply, reciprocal]
    positivity
  · exact fun x => weighted_product f (-x) (k-x)

end Stacks.Sobolev
