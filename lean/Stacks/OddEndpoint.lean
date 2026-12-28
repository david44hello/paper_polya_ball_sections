-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.OddPhi

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Matrix

namespace Stacks.Odd


variable {L a : ℕ} {T t : ℝ}

theorem hasDerivAt_jet (L a : ℕ) (s : ℝ) (ht : 0 < t) :
    HasDerivAt (jet L s a) (jet L s (a + 1) t) t := by
  have h : DifferentiableAt ℝ (jet L s a) t := by
    refine DifferentiableAt.congr_of_eventuallyEq ?_
      ((eventually_gt_nhds ht).mono fun _ hu => jet_expansion L a s hu)
    refine DifferentiableAt.fun_sum fun k _ => ?_
    refine DifferentiableAt.const_mul ?_ _
    exact (Real.hasDerivAt_rpow_const (.inl ht.ne')).differentiableAt.mul (by fun_prop)
  have he : jet L s a =ᶠ[𝓝 t] iteratedDeriv a (phi L s) :=
    (eventually_gt_nhds ht).mono fun _ hu => ite_eq_left hu
  rw [show jet L s (a + 1) t = deriv (jet L s a) t by
    rw [he.deriv_eq, jet, ite_eq_left ht, iteratedDeriv_succ]]
  exact h.hasDerivAt

/-- Every order to be differentiated again extends continuously through zero. -/
theorem continuous_jet (ha : a + 1 < L) (s : ℝ) : Continuous (jet L s a) := by
  have hp (k : ℕ) (hk : k ∈ Finset.range (a + 1)) : 0 < exponent L - k :=
    exponent_pos (by have := Finset.mem_range.mp hk; omega)
  have he : jet L s a = fun t : ℝ => ∑ k ∈ Finset.range (a + 1),
      (scale L * coeff L s a k) * ((max t 0) ^ (exponent L - k) * Real.exp (s * t)) := by
    funext t
    rcases lt_or_ge 0 t with ht | ht
    · simpa only [max_eq_left ht.le] using jet_expansion L a s ht
    · rw [jet_nonpos _ _ _ ht]
      symm
      refine Finset.sum_eq_zero fun k hk => ?_
      simp [max_eq_right ht, Real.zero_rpow (hp k hk).ne']
  rw [he]
  refine continuous_finsetSum _ fun k hk => ?_
  exact continuous_const.mul (((continuous_id.max continuous_const).rpow_const
    (fun _ => .inr (hp k hk).le)).mul (by fun_prop))

/-- Even the last derivative has exponent at least `-1/2`. -/
theorem jet_intervalIntegrable (ha : a < L) (s u v : ℝ) :
    IntervalIntegrable (jet L s a) volume u v := by
  let F (k : ℕ) (t : ℝ) :=
    (scale L * coeff L s a k) * (t ^ (exponent L - k) * Real.exp (s * t))
  have he : jet L s a = (Ioi 0).indicator (fun t => ∑ k ∈ Finset.range (a + 1), F k t) := by
    funext t
    rcases lt_or_ge 0 t with ht | ht
    · rw [indicator_of_mem (mem_Ioi.mpr ht)]
      exact jet_expansion L a s ht
    · rw [indicator_of_notMem (show t ∉ Ioi 0 from ht.not_gt), jet_nonpos _ _ _ ht]
  rw [he, intervalIntegrable_iff]
  refine IntegrableOn.indicator ?_ measurableSet_Ioi
  refine integrable_finsetSum _ fun k hk => ?_
  have hp : -1 < exponent L - k := by
    have hk' : (k : ℝ) + 1 ≤ L := by
      exact_mod_cast (show k + 1 ≤ L by have := Finset.mem_range.mp hk; omega)
    unfold exponent
    linarith
  exact intervalIntegrable_iff.mp
    (((intervalIntegral.intervalIntegrable_rpow' hp).mul_continuousOn
      (g := fun t => Real.exp (s * t)) (by fun_prop)).const_mul _)

theorem jet_integrableOn (ha : a < L) (s : ℝ) (hT : 0 < T) :
    IntegrableOn (jet L s a) (Ioo 0 T) :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mp (jet_intervalIntegrable ha s _ _)

theorem jet_reflected_integrableOn (ha : a < L) (s : ℝ) (hT : 0 < T) :
    IntegrableOn (fun x => jet L s a (T - x)) (Ioo 0 T) := by
  apply (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mp
  simpa only [sub_self, sub_zero] using (jet_intervalIntegrable ha s T 0).comp_sub_left T

def primitive (f : ℝ → ℝ) (t : ℝ) := ∫ u in (0 : ℝ)..t, f u

theorem primitive_nonpos {f : ℝ → ℝ} (hf : ∀ t ≤ 0, f t = 0) (ht : t ≤ 0) :
    primitive f t = 0 := by
  rw [primitive, intervalIntegral.integral_of_ge ht]
  have he : EqOn f (fun _ => 0) (Ioc t 0) := fun u hu => hf u hu.2
  rw [setIntegral_congr_fun measurableSet_Ioc he]
  simp

theorem primitive_jet_nonpos (L a : ℕ) (s : ℝ) (ht : t ≤ 0) :
    primitive (jet L s a) t = 0 :=
  primitive_nonpos (fun _ hu => jet_nonpos L a s hu) ht

theorem continuous_primitive_jet (ha : a < L) (s : ℝ) :
    Continuous (primitive (jet L s a)) :=
  intervalIntegral.continuous_primitive (jet_intervalIntegrable ha s) 0

/-- FTC on the open interval only needs continuity of the *previous*
derivative at the endpoint. This rules out boundary terms. -/
theorem primitive_jet_succ (ha : a + 1 < L) (s : ℝ) :
    primitive (jet L s (a + 1)) = jet L s a := by
  funext t
  rcases le_total 0 t with ht | ht
  · rw [primitive, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
      (continuous_jet ha s).continuousOn
      (fun u hu => hasDerivAt_jet L a s hu.1) (jet_intervalIntegrable ha s 0 t),
      jet_nonpos _ _ _ le_rfl, sub_zero]
  · rw [primitive_jet_nonpos _ _ _ ht, jet_nonpos _ _ _ ht]

theorem hasDerivAt_primitive_jet (ha : a + 1 < L) (s t : ℝ) :
    HasDerivAt (primitive (jet L s a)) (jet L s a t) t :=
  intervalIntegral.integral_hasDerivAt_right (jet_intervalIntegrable (by omega : a < L) s _ _)
    ((continuous_jet ha s).stronglyMeasurableAtFilter _ _) (continuous_jet ha s).continuousAt

end Stacks.Odd

end
