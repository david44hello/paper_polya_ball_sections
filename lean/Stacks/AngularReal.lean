-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Stacks.AngularRealization
public import Stacks.AngularAverage
@[expose] public noncomputable section
open Drum MeasureTheory Set Filter Topology Metric Real
open scoped ENNReal RealInnerProductSpace FourierTransform ComplexConjugate
namespace Stacks.Angular
open Stacks.Stationary
variable {n l j : ℕ} {R a : ℝ} {c : Euc n} {v z : Projection.H n}


theorem phase_real (a : ℝ) (c p : Euc n) (δ y : ℂ) :
    (conj δ * (Complex.exp ((2*π*⟪c,p⟫:ℝ)*Complex.I) * y)).re =
      ⟪y,Pair.phase c p δ⟫ := by
  rw [real_inner_comm (Pair.phase c p δ) y,real_inner_eq_re_inner ℂ,RCLike.inner_apply',Pair.phase,
    map_mul (starRingEnd ℂ),← Complex.exp_conj,map_mul (starRingEnd ℂ),Complex.conj_ofReal,Complex.conj_I]
  simp only [neg_mul, Complex.ofReal_neg,neg_mul_neg,mul_neg,neg_neg]
  rw [mul_comm _ (conj δ),mul_assoc (conj δ)]
  rfl

theorem real_average (hr : 0 < R) (hv : Inside c R v) (x : Euc n) (a : ℝ) (l : ℕ)
    (δ : ℂ) (t : ℝ) :
    (conj δ * average a c x l v t).re = realMoment x l (Pair.row a c δ (signal v)) t := by
  obtain ⟨hi,he⟩ := disintegrate hr hv x a l t
  rw [he,← integral_const_mul]
  refine (integral_re (hi.const_mul (conj δ))).symm.trans ?_
  refine integral_congr_ae (ae_of_all _ fun θ => ?_)
  change (conj δ * innerAvg a c x l v t θ).re = _
  rw [innerAvg,line_eq,mul_left_comm,← Complex.ofReal_pow,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,phase_real a c]
  rfl

theorem selected {x : Euc n} (hr : 0 < R) (hv : Inside c R v)
    (h : projection x l (coefficient a c v l) ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ average a c x l v t ≠ 0 := by
  by_contra! hz
  have ht : Tendsto (fun r : ℝ => (r:ℂ)) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [Complex.ofReal_zero] using
        ((Complex.continuous_ofReal.tendsto 0).mono_left
          (nhdsWithin_le_nhds (s := Ioi (0:ℝ))))
    · filter_upwards [self_mem_nhdsWithin] with r h'
      exact Complex.ofReal_ne_zero.mpr (ne_of_gt h')
  have he : average a c x l v = (fun _ => (0:ℂ)) := by
    apply ((average_entire hr hv x l a).differentiableOn.analyticOnNhd isOpen_univ).eq_of_frequently_eq
      (differentiable_const (0:ℂ) |>.differentiableOn |>.analyticOnNhd isOpen_univ)
    apply ht.frequently
    exact (show ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), average a c x l v t = 0 from
      Eventually.mono self_mem_nhdsWithin hz).frequently
  apply h
  rw [← average_coefficient hr hv,he,iteratedDeriv_const]
  simp

theorem nonzero_real {x : Euc n} (hr : 0 < R) (hv : Inside c R v)
    (h : projection x l (coefficient a c v l) ≠ 0) :
    ∃ δ : ℂ, ∃ t : ℝ, 0 < t ∧ (conj δ * average a c x l v t).re ≠ 0 := by
  obtain ⟨t,ht,hh⟩ := selected hr hv h
  refine ⟨average a c x l v t,t,ht,?_⟩
  have hpow := (sq_pos_of_pos (norm_pos_iff.mpr hh)).ne'
  rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_re]
  exact hpow

end Stacks.Angular
