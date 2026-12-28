-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.Means

@[expose] public noncomputable section
open Drum MeasureTheory Set Real
open scoped ContDiff
namespace Stacks.Domain
variable {A : Domain} {v : Euc A.dim → ℝ} {s : ℝ}

theorem grad_nonneg (v : Euc A.dim → ℝ) (x : Euc A.dim) : 0 ≤ gradSq v x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem grad_integrable (hv : v ∈ testFunctions A.carrier) : Integrable (gradSq v) := by
  unfold gradSq
  apply integrable_finsetSum
  intro i _
  have hc : Continuous (pd i v) :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).continuous.comp
      (hv.1.continuous_fderiv (by simp))
  have hs : HasCompactSupport (pd i v) := hv.2.1.fderiv_apply ℝ (EuclideanSpace.single i 1)
  exact (show Continuous (fun x => pd i v x ^ 2) from hc.pow 2).integrable_of_hasCompactSupport
    (hs.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num))

theorem cheeger_nonneg (A : Domain) : 0 ≤ A.cheeger := by
  apply Real.sInf_nonneg
  rintro _ ⟨f, _, _, rfl⟩
  exact div_nonneg (integral_nonneg fun _ => sqrt_nonneg _)
    (integral_nonneg fun _ => abs_nonneg _)

theorem cheeger_test (hv : v ∈ testFunctions A.carrier) :
    A.cheeger * (∫ x in A.carrier, |v x|) ≤ ∫ x in A.carrier, √(gradSq v x) := by
  by_cases hz : v = 0
  · rw [hz, show (∫ x in A.carrier, |(0 : Euc A.dim → ℝ) x|) = 0 by simp, mul_zero]
    exact integral_nonneg fun _ => sqrt_nonneg _
  have hsupport : (∫ x in A.carrier, |v x|) = ∫ x, |v x| := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    exact abs_eq_zero.mpr (by_contra fun hn => hx (hv.2.2 (subset_tsupport v hn)))
  have hpos : 0 < ∫ x in A.carrier, |v x| := by
    rw [hsupport]
    obtain ⟨x,hx⟩ := Function.ne_iff.mp hz
    exact hv.1.continuous.abs.integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (hv.2.1.comp_left (g := fun t : ℝ => |t|) abs_zero) (fun _ => abs_nonneg _)
      (abs_ne_zero.mpr hx)
  apply (le_div_iff₀ hpos).mp
  refine csInf_le ⟨0, ?_⟩ ⟨v, hv, hz, rfl⟩
  rintro _ ⟨w, _, _, rfl⟩
  exact div_nonneg (integral_nonneg fun _ => sqrt_nonneg _)
    (integral_nonneg fun _ => abs_nonneg _)

/-- The test 2v−v² is in the same smooth core. -/
def clip (v : Euc A.dim → ℝ) (x : Euc A.dim) := (2 - v x) * v x

theorem clip_mem (hv : v ∈ testFunctions A.carrier) :
    clip (A := A) v ∈ testFunctions A.carrier := by
  have hsub : tsupport (clip (A := A) v) ⊆ tsupport v := by
    apply closure_mono
    exact fun _ hx => right_ne_zero_of_mul hx
  exact ⟨(contDiff_const.sub hv.1).mul hv.1,
    (show IsCompact (tsupport v) from hv.2.1).of_isClosed_subset (isClosed_tsupport _) hsub,
    hsub.trans hv.2.2⟩

theorem clip_gradient (hv : v ∈ testFunctions A.carrier) (x : Euc A.dim) :
    gradSq (clip (A := A) v) x = (2 * (1 - v x))^2 * gradSq v x := by
  have hv' := (hv.1.differentiable (by simp)) x
  have hp (i : Fin A.dim) : pd i (clip (A := A) v) x = 2 * (1-v x) * pd i v x := by
    have hd := ((hv'.hasFDerivAt.const_sub 2).mul hv'.hasFDerivAt).fderiv
    unfold pd clip
    erw [hd]
    simp
    ring
  simp only [gradSq, hp, mul_pow, Finset.mul_sum]

theorem clip_pointwise (hv : v ∈ testFunctions A.carrier) (hs : 0 < s) (x : Euc A.dim) :
    √s * √(gradSq (clip (A := A) v) x) ≤ (1-v x)^2 + s * gradSq v x := by
  have hn := grad_nonneg (A := A) v x
  rw [clip_gradient hv, ← sqrt_mul hs.le, sqrt_le_iff]
  exact ⟨by positivity, by nlinarith only [sq_nonneg ((1-v x)^2 - s * gradSq v x)]⟩

theorem residual_integrable (hv : v ∈ testFunctions A.carrier) :
    IntegrableOn (fun x => (1-v x)^2) A.carrier := by
  have h₀ : IntegrableOn (fun _ : Euc A.dim => (1 : ℝ)) A.carrier :=
    integrableOn_const A.good.2.2.ne
  have h₁ : Integrable v := hv.1.continuous.integrable_of_hasCompactSupport hv.2.1
  have h₂ : Integrable (fun y => v y ^ 2) :=
    (show Continuous (fun y => v y ^ 2) from hv.1.continuous.pow 2).integrable_of_hasCompactSupport
      (hv.2.1.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num))
  simp_rw [sub_sq, one_pow, mul_one]
  exact (h₀.sub (h₁.integrableOn.const_mul _)).add h₂.integrableOn

theorem clip_cost (hv : v ∈ testFunctions A.carrier) (hs : 0 < s) :
    √s * A.cheeger * (A.size - cost A.carrier s v) ≤ cost A.carrier s v := by
  have hw := clip_mem hv
  have hi := residual_integrable hv
  have hj := (grad_integrable hv).integrableOn (s := A.carrier)
  have hg : (∫ x in A.carrier, gradSq v x) ≤ energy v :=
    setIntegral_le_integral (grad_integrable hv) (ae_of_all _ (grad_nonneg (A := A) v))
  have hm : A.size - cost A.carrier s v ≤ ∫ x in A.carrier, |clip (A := A) v x| := by
    have hc : IntegrableOn (fun _ : Euc A.dim => (1:ℝ)) A.carrier :=
      integrableOn_const A.good.2.2.ne
    have hab : IntegrableOn (fun x => |clip (A := A) v x|) A.carrier :=
      (hw.1.continuous.abs.integrable_of_hasCompactSupport (μ := volume)
      (hw.2.1.comp_left (g := fun t : ℝ => |t|) abs_zero)).integrableOn (s := A.carrier)
    have he : (∫ x in A.carrier, (1:ℝ)) = A.size := by
      rw [setIntegral_const, smul_eq_mul, mul_one]
      rfl
    unfold cost
    apply le_trans (sub_le_sub_left (le_add_of_nonneg_right
      (mul_nonneg hs.le (energy_nonneg v))) A.size)
    rw [← he, ← integral_sub hc hi]
    refine integral_mono (hc.sub hi) hab fun x => ?_
    change 1 - (1 - v x)^2 ≤ |(2 - v x) * v x|
    exact le_trans (le_of_eq (by ring)) (le_abs_self _)
  rw [mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left hm A.cheeger_nonneg).trans (cheeger_test hw))
    (sqrt_nonneg s)) ?_
  rw [← integral_const_mul]
  apply le_trans (integral_mono_of_nonneg
    (ae_of_all _ fun _ => mul_nonneg (sqrt_nonneg s) (sqrt_nonneg _))
    (hi.add (hj.const_mul s)) (ae_of_all _ (clip_pointwise hv hs)))
  simp only [Pi.add_apply]
  rw [integral_add hi (hj.const_mul s), integral_const_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hg hs.le)

/-- Section B8. The variational Cheeger comparison needs no existence
theorem for a minimizer. Apply the test separately to each smooth competitor. -/
theorem cheeger_loss (A : Domain) (hs : 0 < s) :
    √s * A.cheeger * (A.size - A.loss s) ≤ A.loss s := by
  have hc := A.cheeger_nonneg
  have hp : 0 < 1 + √s * A.cheeger := by positivity
  have hm : √s * A.cheeger * A.size / (1 + √s * A.cheeger) ≤ A.loss s := by
    apply Drum.le_loss
    intro v hv
    rw [div_le_iff₀ hp]
    linarith only [clip_cost hv hs]
  rw [div_le_iff₀ hp] at hm
  linarith only [hm]

end Stacks.Domain
