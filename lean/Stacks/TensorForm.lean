-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.Domains
public import Drum.Proofs.Variational

@[expose] public section

open Drum MeasureTheory Set
open scoped ContDiff ENNReal

noncomputable section
namespace Stacks.Tensor

/-- Volume restricted to the drum and normalized to have mass one. -/
def prob (D : Domain) : Measure (Euc D.dim) :=
  (volume D.carrier)⁻¹ • volume.restrict D.carrier

instance prob_isProbabilityMeasure (D : Domain) : IsProbabilityMeasure (prob D) := by
  constructor
  simp [prob, ENNReal.inv_mul_cancel D.good.2.1.ne' D.good.2.2.ne]

variable {D : Domain} {v : Euc D.dim → ℝ} {s : ℝ}

theorem integral_prob (D : Domain) (f : Euc D.dim → ℝ) :
    (∫ x, f x ∂prob D) = (∫ x in D.carrier, f x) / D.size := by
  rw [prob, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, div_eq_inv_mul]
  rfl

theorem pd_test (hv : v ∈ testFunctions D.carrier) (i : Fin D.dim) :
    pd i v ∈ testFunctions D.carrier :=
  ⟨(hv.1.fderiv_right (by simp)).clm_apply contDiff_const,
    hv.2.1.fderiv_apply ℝ _, (tsupport_fderiv_apply_subset ℝ _).trans hv.2.2⟩

theorem int_test (hv : v ∈ testFunctions D.carrier) (μ : Measure (Euc D.dim))
    [IsLocallyFiniteMeasure μ] : Integrable v μ :=
  hv.1.continuous.integrable_of_hasCompactSupport hv.2.1

theorem int_sq_test (hv : v ∈ testFunctions D.carrier) (μ : Measure (Euc D.dim))
    [IsLocallyFiniteMeasure μ] : Integrable (fun x => v x ^ 2) μ :=
  (show Continuous (fun x => v x ^ 2) from hv.1.continuous.pow 2).integrable_of_hasCompactSupport
    (hv.2.1.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num))

def square (D : Domain) (v : Euc D.dim → ℝ) : ℝ := ∫ x, v x ^ 2 ∂prob D

def kinetic (D : Domain) (v : Euc D.dim → ℝ) : ℝ := ∑ i, square D (pd i v)

/-- The normalized shifted Dirichlet form on a real trial. -/
def form (D : Domain) (s : ℝ) (v : Euc D.dim → ℝ) : ℝ := square D v + s * kinetic D v

theorem kinetic_nonneg (D : Domain) (v : Euc D.dim → ℝ) : 0 ≤ kinetic D v :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _

theorem kinetic_eq (hv : v ∈ testFunctions D.carrier) : kinetic D v = energy v / D.size := by
  unfold kinetic square energy gradSq
  rw [integral_finsetSum _ fun i _ => int_sq_test (pd_test hv i) volume, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_prob, setIntegral_eq_integral_of_forall_compl_eq_zero]
  intro x hx
  have hz : pd i v x = 0 := by
    by_contra h
    exact hx ((pd_test hv i).2.2 (subset_tsupport _ h))
  simp [hz]

theorem form_smul (hv : v ∈ testFunctions D.carrier) (s c : ℝ) :
    form D s (c • v) = c ^ 2 * form D s v := by
  have hpd (i : Fin D.dim) : pd i (c • v) = c • pd i v := by
    ext x
    rw [pd, fderiv_const_smul (hv.1.differentiable (by simp) x)]
    rfl
  have hsquare (w : Euc D.dim → ℝ) : square D (c • w) = c ^ 2 * square D w := by
    simp only [square, Pi.smul_apply, smul_eq_mul, mul_pow, integral_const_mul]
  simp only [form, kinetic, hpd, hsquare, ← Finset.mul_sum]
  ring

theorem cost_eq (hv : v ∈ testFunctions D.carrier) (s : ℝ) :
    cost D.carrier s v / D.size =
      1 - 2 * (∫ x, v x ∂prob D) + form D s v := by
  have hc : IntegrableOn (fun _ : Euc D.dim => (1 : ℝ)) D.carrier :=
    integrableOn_const D.good.2.2.ne
  have hi := (int_test hv volume).integrableOn (s := D.carrier)
  have hj := (int_sq_test hv volume).integrableOn (s := D.carrier)
  have hone : (∫ _ in D.carrier, (1 : ℝ)) = D.size := by
    simp [Domain.size, vol, Measure.real]
  unfold cost form square
  simp_rw [sub_sq, one_pow, mul_one]
  rw [integral_add (hc.sub' (hi.const_mul 2)) hj, integral_sub hc (hi.const_mul 2),
    hone, integral_const_mul, kinetic_eq hv, integral_prob, integral_prob]
  have := D.size_pos
  field_simp
  ring

/-- Bound the reciprocal of the remaining fraction by any mean-one test.
Rescale by the remaining fraction itself before comparing with the infimum. -/
theorem reciprocal_le_form (hs : 0 ≤ s) (hz : D.fraction s < 1)
    (hv : v ∈ testFunctions D.carrier) (hm : (∫ x, v x ∂prob D) = 1) :
    1 / (1 - D.fraction s) ≤ form D s v := by
  let r := 1 - D.fraction s
  have hr : 0 < r := sub_pos.mpr hz
  have ht := (testFunctions D.carrier).smul_mem r hv
  have h : D.fraction s ≤ cost D.carrier s (r • v) / D.size :=
    div_le_div_of_nonneg_right (loss_le_cost hs ht) D.size_pos.le
  rw [cost_eq ht, form_smul hv] at h
  simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul, hm] at h
  apply (div_le_iff₀ hr).mpr
  apply le_of_mul_le_mul_left _ hr
  change r * 1 ≤ r * (form D s v * r)
  have he : D.fraction s = 1 - r := by unfold r; ring
  rw [he] at h
  linarith

/-- The mean-one tests determine the reciprocal, without any existence
or regularity assumption on an optimizer. -/
theorem le_reciprocal (hs : 0 ≤ s) (hz : D.fraction s < 1) {c : ℝ}
    (h : ∀ v ∈ testFunctions D.carrier, (∫ x, v x ∂prob D) = 1 → c ≤ form D s v) :
    c ≤ 1 / (1 - D.fraction s) := by
  have hr := sub_pos.mpr hz
  by_cases hc : 0 < c
  · suffices 1 - 1 / c ≤ D.fraction s by
      apply (le_div_iff₀ hr).mpr
      have h' := (le_div_iff₀ hc).mp (show 1 - D.fraction s ≤ 1 / c by linarith)
      rwa [mul_comm]
    apply (le_div_iff₀ D.size_pos).mpr
    apply le_loss
    intro w hw
    rw [← le_div_iff₀ D.size_pos, cost_eq hw]
    let m := ∫ x, w x ∂prob D
    have hq : c * m ^ 2 ≤ form D s w := by
      by_cases hm : m = 0
      · rw [hm, zero_pow (by decide : 2 ≠ 0), mul_zero]
        exact add_nonneg (integral_nonneg fun _ => sq_nonneg _)
          (mul_nonneg hs (kinetic_nonneg _ _))
      have ht := (testFunctions D.carrier).smul_mem m⁻¹ hw
      have h1 : (∫ x, (m⁻¹ • w) x ∂prob D) = 1 := by
        simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul]
        exact inv_mul_cancel₀ hm
      have hh := h _ ht h1
      rw [form_smul hw, inv_pow, ← div_eq_inv_mul] at hh
      exact (le_div_iff₀ (sq_pos_of_ne_zero hm)).mp hh
    change 1 - 1 / c ≤ 1 - 2 * m + form D s w
    have he : 2 * m - c * m ^ 2 ≤ 1 / c := by
      apply (le_div_iff₀ hc).mpr
      linarith [sq_nonneg (c * m - 1)]
    linarith
  · exact le_trans (le_of_not_gt hc) (div_pos one_pos hr).le

/-- A small multiple of a positive bump improves on the zero trial. -/
theorem fraction_lt (D : Domain) (hs : 0 ≤ s) : D.fraction s < 1 := by
  obtain ⟨x, hx⟩ := D.inhabited_set
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp D.good.1 x hx
  let b : ContDiffBump x := ⟨r / 4, r / 2, by linarith, by linarith⟩
  have hb : (b : Euc D.dim → ℝ) ∈ testFunctions D.carrier := by
    refine ⟨b.contDiff, b.hasCompactSupport, ?_⟩
    rw [b.tsupport_eq]
    have hb' : b.rOut < r := by change r / 2 < r; linarith
    exact (Metric.closedBall_subset_ball hb').trans hball
  let m := ∫ z, b z ∂prob D
  have hm : 0 < m := by
    unfold m
    rw [integral_prob, setIntegral_eq_integral_of_forall_compl_eq_zero]
    · refine div_pos (hb.1.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
        hb.2.1 b.nonneg' (x := x) ?_) D.size_pos
      rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)]
      exact one_ne_zero
    intro z hz
    by_contra h
    exact hz (hb.2.2 (subset_tsupport _ h))
  have hq : 0 < form D s b + 1 :=
    add_pos_of_nonneg_of_pos (add_nonneg (integral_nonneg fun _ => sq_nonneg _)
      (mul_nonneg hs (kinetic_nonneg _ _))) one_pos
  let c := m / (form D s b + 1)
  have hc : 0 < c := div_pos hm hq
  have he : c * (form D s b + 1) = m := div_mul_cancel₀ _ hq.ne'
  have ht := (testFunctions D.carrier).smul_mem c hb
  refine lt_of_le_of_lt (div_le_div_of_nonneg_right (loss_le_cost hs ht) D.size_pos.le) ?_
  rw [cost_eq ht, form_smul hb]
  simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul]
  change 1 - 2 * (c * m) + c ^ 2 * form D s b < 1
  linarith [congrArg (c * ·) he, mul_pos hc hm, sq_nonneg c]

end Stacks.Tensor
end
