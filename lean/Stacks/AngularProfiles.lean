-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Stacks.AngularRealization
public import Stacks.AngularReal
public import Stacks.Factor
@[expose] public noncomputable section
open Drum MeasureTheory Set Filter Topology Metric Real
open scoped ENNReal RealInnerProductSpace FourierTransform ComplexConjugate
namespace Stacks.Angular
open Stacks.Stationary
variable {n l j : ℕ} {R a : ℝ} {c : Euc n} {v z : Projection.H n}


theorem factor (ha : 0 < a) (hr : 0 < R) (hv : Inside c R v) (x : Euc n)
    (hl : ∀ j < l, ¬ active a c v j) (δ : ℂ) (b : ℝ) (hb : 0 < b) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ (∀ t : ℝ, (F t).im = 0) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ w : ℂ, ‖F (w^2)‖ ≤ C * Real.exp (a*R*|w.im|)) ∧
      (∀ t : ℝ, (conj δ * average a c x l v t).re / b = t^l * (F (t^2 : ℂ)).re) := by
  let A := average a c x l v
  let d := (b:ℂ)⁻¹ * conj δ
  have hh : Differentiable ℂ (fun z => d * A z) :=
    (average_entire hr hv x l a).const_mul d
  have hc : ∃ C : ℝ, 0 < C ∧ ∀ z, ‖d * A z‖ ≤ C * Real.exp (a*R*|z.im|) := by
    let M := ∫ p, ‖amplitude x l v p‖ ∂onProduct n
    have hm : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
    refine ⟨‖d‖*M+1,by positivity,fun w => ?_⟩
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_left (average_bound ha hr hv x l w) (norm_nonneg d)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.exp_pos _).le
  have hp (w) : d * A (-w) = (-1:ℂ)^l * (d*A w) := by
    unfold A
    rw [average_parity hr hv,mul_left_comm]
  have hz (j : ℕ) (hj : j < l) : iteratedDeriv j (fun z => d * A z) 0 = 0 := by
    have he (θ : Direction n) : coefficient a c v j θ.val = 0 :=
      by_contra fun hn => hl j hj ⟨θ,hn⟩
    rw [iteratedDeriv_const_mul_field]
    unfold A
    rw [average_coefficient hr hv,projection]
    simp [he]
  obtain ⟨F,hf,hreal,hB,he⟩ := Factor.factor (mul_pos ha hr) hh hc hp hz
  refine ⟨F,hf,hreal,hB,fun t => ?_⟩
  rw [← he]
  dsimp only [A,d]
  rw [mul_assoc,← Complex.ofReal_inv,Complex.mul_re ((b⁻¹:ℝ):ℂ),Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,div_eq_inv_mul]

theorem profiles (hn : 1 ≤ n) : Profiles n := by
  intro a ha c R hr v z hv hne hz
  obtain ⟨l,x,hmin,hsel⟩ := choose_degree hn ha hr hv hne hz
  have hp : ∃ δ : ℂ, ∃ t : ℝ, 0 < t ∧
      ((conj δ * average a c x l v t).re ≠ 0 ∨ (conj δ * average a c x l z t).re ≠ 0) := by
    rcases hsel with h|h
    · obtain ⟨δ,t,ht,hh⟩ := nonzero_real hr hv h
      exact ⟨δ,t,ht,Or.inl hh⟩
    · obtain ⟨δ,t,ht,hh⟩ := nonzero_real hr hz h
      exact ⟨δ,t,ht,Or.inr hh⟩
  obtain ⟨δ,t,ht,hh⟩ := hp
  obtain ⟨F,hf,hfr,⟨C,hc,hC⟩,he⟩ := factor ha hr hv x (fun j hj => (hmin j hj).1) δ 1 one_pos
  obtain ⟨G,hg,hgr,⟨D,_,hD⟩,he'⟩ := factor ha hr hz x (fun j hj => (hmin j hj).2) δ a ha
  refine ⟨l,x,δ,F,G,?_,hf,hg,hfr,hgr,
    ⟨max C D,hc.trans_le (le_max_left _ _),fun w =>
      ⟨(hC w).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le),
       (hD w).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)⟩⟩,?_⟩
  · intro r _
    refine ⟨by simpa only [div_one,real_average hr hv] using he r,?_⟩
    rw [← he',real_average hr hz]
    unfold realMoment
    simp_rw [← mul_div_assoc,integral_div]
  · rintro ⟨hF,hG⟩
    have h0 := he t
    have h1 := he' t
    rw [div_one,hF,Complex.zero_re,mul_zero] at h0
    rw [hG,Complex.zero_re,mul_zero] at h1
    exact hh.elim (fun h => h h0) (fun h => h ((div_eq_zero_iff.mp h1).resolve_right ha.ne'))

end Stacks.Angular
