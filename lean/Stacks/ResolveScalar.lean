-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Stacks.PatchTrace
public import Drum.Analysis

@[expose] public noncomputable section

open Drum MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace Stacks.Resolve

variable {d : ℕ} {U : Set (Euc d)}

/-! Smooth scalar substitution used to compare an approximate minimum with a
competitor of smaller absolute value. -/

open Real

private def shrink (δ x : ℝ) := x - δ * (x / √(δ^2 + x^2))

variable {δ : ℝ}

private theorem radius (hδ : 0 < δ) (x : ℝ) :
    δ ≤ √(δ^2 + x^2) ∧ |x| ≤ √(δ^2 + x^2) := by
  constructor
  · exact (le_sqrt hδ.le (by positivity)).2 (le_add_of_nonneg_right (sq_nonneg _))
  · exact (le_sqrt (abs_nonneg _) (by positivity)).2 (by rw [sq_abs]; exact le_add_of_nonneg_left (sq_nonneg _))

private theorem shrink_deriv (hδ : 0 < δ) (x : ℝ) :
    HasDerivAt (shrink δ) (1 - (δ / √(δ^2 + x^2))^3) x := by
  have hp : 0 < δ^2 + x^2 := by positivity
  have hr : 0 < √(δ^2 + x^2) := sqrt_pos.mpr hp
  have hs : HasDerivAt (fun y : ℝ => δ^2 + y^2) (2*x) x := by
    convert (hasDerivAt_pow 2 x).const_add (δ^2) using 1
    ring
  have h := (hasDerivAt_id' x).sub
    (((hasDerivAt_id' x).div (hs.sqrt hp.ne') hr.ne').const_mul δ)
  let r := √(δ^2 + x^2)
  have he : 1 - (δ / r)^3 = 1 - δ * ((1 * r - x * (2*x / (2*r))) / r^2) := by
    have hsqr : r^2 = δ^2 + x^2 := sq_sqrt hp.le
    change 0 < r at hr
    field_simp
    nlinarith only [hsqr, congrArg (fun a : ℝ => δ * a) hsqr]
  rw [he]
  exact h

private theorem shrink_smooth (hδ : 0 < δ) : ContDiff ℝ ∞ (shrink δ) := by
  have hs : ContDiff ℝ ∞ (fun y : ℝ => √(δ^2 + y^2)) :=
    (contDiff_const.add (contDiff_id.pow 2)).sqrt (fun y => by
      change δ^2 + y^2 ≠ 0
      positivity)
  exact contDiff_id.sub (contDiff_const.mul (contDiff_id.fun_div hs fun y => by
    change √(δ^2 + y^2) ≠ 0
    positivity))

/-- The pointwise saving in the squared distance controls the excess in L¹. -/
private theorem shrink_sq (hδ : 0 < δ) (x y : ℝ) :
    (shrink δ x - y)^2 + 2 * δ * |x| ≤
      (x-y)^2 + 2 * δ * |y| + 3 * δ^2 := by
  let r := √(δ^2 + x^2)
  obtain ⟨hd, hx⟩ := radius hδ x
  have hr : 0 < r := hδ.trans_le hd
  have hr2 : r^2 = δ^2 + x^2 := sq_sqrt (by positivity)
  have hq : |x / r| ≤ 1 := by
    rw [abs_div, abs_of_pos hr, div_le_iff₀ hr, one_mul]
    exact hx
  have ha : |x| - δ ≤ x / r * x := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hr]
    change δ ≤ r at hd
    change |x| ≤ r at hx
    nlinarith only [hr2, mul_le_mul_of_nonneg_right hx hr.le,
      mul_le_mul_of_nonneg_left hd hδ.le]
  have hb : x / r * y ≤ |y| :=
    (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) hq)
  have hc : (x / r)^2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) hq
  change (x - δ * (x / r) - y)^2 + _ ≤ _
  linarith only [mul_le_mul_of_nonneg_left ha hδ.le,
    mul_le_mul_of_nonneg_left hb hδ.le, mul_le_mul_of_nonneg_left hc (sq_nonneg δ)]

private theorem shrink_test (hδ : 0 < δ) (u : testFunctions U) :
    shrink δ ∘ u.val ∈ testFunctions U := by
  have hz : shrink δ 0 = 0 := by simp [shrink]
  exact ⟨(shrink_smooth hδ).comp u.property.1, u.property.2.1.comp_left hz,
    (tsupport_comp_subset hz u.val).trans u.property.2.2⟩

private theorem grad_int (u : testFunctions U) : Integrable (gradSq u.val) := by
  apply integrable_finsetSum
  intro i _
  have hc : Continuous (pd i u.val) :=
    (u.property.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hs : HasCompactSupport (pd i u.val) :=
    u.property.2.1.fderiv_apply ℝ (EuclideanSpace.single i 1)
  exact (show Continuous (fun x => pd i u.val x ^ 2) from hc.pow 2).integrable_of_hasCompactSupport
    (hs.comp_left (g := fun t : ℝ => t^2) (by norm_num))

private theorem shrink_energy (hδ : 0 < δ) (u : testFunctions U) :
    energy (shrink δ ∘ u.val) ≤ energy u.val := by
  refine integral_mono (grad_int ⟨_, shrink_test hδ u⟩) (grad_int u) fun x => ?_
  let r := √(δ^2 + u.val x ^ 2)
  have hdr : δ ≤ r := (radius hδ _).1
  have hr : 0 < r := hδ.trans_le hdr
  have hq : (δ / r)^3 ≤ 1 :=
    pow_le_one₀ (div_nonneg hδ.le hr.le) ((div_le_one hr).2 hdr)
  have hb : (1 - (δ / r)^3)^2 ≤ 1 :=
    pow_le_one₀ (sub_nonneg.mpr hq) (sub_le_self _ (by positivity))
  have he := ((shrink_deriv hδ (u.val x)).comp_hasFDerivAt x
    (u.property.1.differentiable (by simp) x).hasFDerivAt).fderiv
  apply Finset.sum_le_sum
  intro i _
  have hi : pd i (shrink δ ∘ u.val) x = (1 - (δ / r)^3) * pd i u.val x := by
    unfold pd
    rw [he]
    rfl
  rw [hi, mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) hb

private theorem off (u : testFunctions U) (x : Euc d) (hx : x ∉ U) : u.val x = 0 := by
  by_contra hn
  exact hx (u.property.2.2 (subset_tsupport _ (Function.mem_support.mpr hn)))

private theorem mass_on (u : testFunctions U) :
    (∫ x in U, u.val x ^ 2) = mass u.val :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [off u x hx]

private theorem abs_on (u : testFunctions U) :
    (∫ x in U, |u.val x|) = ∫ x, |u.val x| :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [off u x hx]

private theorem sq_int (u : testFunctions U) :
    IntegrableOn (fun x => u.val x ^ 2) U :=
  ((u.property.1.continuous.memLp_of_hasCompactSupport u.property.2.1
    (p := 2) (μ := volume)).integrable_sq).integrableOn

private theorem abs_int (u : testFunctions U) :
    IntegrableOn (fun x => |u.val x|) U :=
  (u.property.1.continuous.integrable_of_hasCompactSupport u.property.2.1).abs.integrableOn

/-- The comparison costs a constant times δ² only inside the finite-volume set. -/
theorem competitor (hU : IsFiniteVolOpen U) (hδ : 0 < δ) (u f : testFunctions U) :
    ∃ w : testFunctions U, energy w.val ≤ energy u.val ∧
      mass (w-f).val + 2 * δ * (∫ x, |u.val x|) ≤
        mass (u-f).val + 2 * δ * (∫ x, |f.val x|) + volume.real U * (3 * δ^2) := by
  let w : testFunctions U := ⟨_, shrink_test hδ u⟩
  refine ⟨w, shrink_energy hδ u, ?_⟩
  have hc : IntegrableOn (fun _ : Euc d => 3 * δ^2) U := integrableOn_const hU.2.2.ne
  have hu := (abs_int u).const_mul (2*δ)
  have hf := (abs_int f).const_mul (2*δ)
  have h := integral_mono ((sq_int (w-f)).fun_add hu) (((sq_int (u-f)).fun_add hf).fun_add hc)
    (fun x => shrink_sq hδ (u.val x) (f.val x))
  simp only [integral_add (sq_int (w-f)) hu,
    integral_add ((sq_int (u-f)).fun_add hf) hc, integral_add (sq_int (u-f)) hf,
    integral_const_mul, setIntegral_const, smul_eq_mul, mass_on, abs_on] at h
  rw [mul_left_comm (volume.real U) 3]
  exact h

end Stacks.Resolve
