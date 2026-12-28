-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Stacks.BoundedVolume
public import Stacks.StretchAxes

@[expose] public noncomputable section
open Drum MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace ContDiff
namespace Stacks.Splitting
open Stretch

variable {m p d : ℕ} {U : Set (Euc d)} {x : ℕ → Test d}


/-- Pull volume back by the diffeomorphism in the definition of convergence.
The first derivative bound alone suffices here. -/
theorem original_volume (hu : Limit x U) :
    Tendsto (fun j => vol (x j).U) atTop (𝓝 (vol U)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have hv := vol_pos hu.smooth.1
  let b := ε / 2 / vol U
  have hb : 0 < b := by unfold b; positivity
  let I := ContinuousLinearMap.id ℝ (Euc d)
  have hd : |I.det| = 1 := by
    change |LinearMap.det (LinearMap.id : Module.End ℝ (Euc d))| = 1
    simp
  have hc : Continuous (fun A : Bounded.Op d => |A.det|) :=
    ContinuousLinearMap.continuous_det.abs
  obtain ⟨δ,hδ,hnear⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := I)) b hb
  obtain ⟨n,hn,hl⟩ := ((eventually_ge_atTop 1).and
    (Bounded.margin_zero.eventually_lt_const hδ)).exists
  filter_upwards [hu.conv n] with j hj
  obtain ⟨f,e,_,hs,_,heq,_,h⟩ := hj
  have he' := hs.differentiable (by simp)
  have hh (z : Euc d) : ‖|(fderiv ℝ e z).det| - 1‖ ≤ b := by
    have hm := h 1 hn z
    change ‖iteratedFDeriv ℝ 1 (fun z => e z - id z) z‖ < _ at hm
    rw [norm_iteratedFDeriv_one, fderiv_fun_sub (he' z) differentiableAt_id, fderiv_id] at hm
    have hdist : dist (fderiv ℝ e z) I < δ := by rw [dist_eq_norm]; exact hm.trans hl
    have ht := hnear hdist
    rw [hd,dist_eq_norm] at ht
    exact ht.le
  let g := fun z => |(fderiv ℝ e z).det|
  have hct : Continuous g := hc.comp (hs.continuous_fderiv (by simp))
  have hi : IntegrableOn g U :=
    (hct.continuousOn.integrableOn_compact hu.smooth.1.2.1.isCompact_closure).mono_set subset_closure
  have hj' : vol (x j).U = ∫ z in U, g z := by
    rw [← heq]
    have hchange := integral_image_eq_integral_abs_det_fderiv_smul volume
      hu.smooth.1.1.measurableSet (fun z _ => (he' z).hasFDerivAt.hasFDerivWithinAt)
      e.injective.injOn (fun _ => (1:ℝ))
    simpa [g,vol,Measure.real] using hchange
  have hid : vol U = ∫ _ in U, (1:ℝ) := by simp [vol,Measure.real]
  rw [dist_eq_norm,hj',hid,← integral_sub hi (integrableOn_const hu.smooth.1.2.1.measure_lt_top.ne)]
  refine lt_of_le_of_lt (norm_setIntegral_le_of_norm_le_const
    hu.smooth.1.2.1.measure_lt_top (fun z _ => hh z)) ?_
  change b * vol U < ε
  rw [show b = ε / 2 / vol U from rfl,div_mul_cancel₀ _ hv.ne']
  linarith

/-- Divide the determinant product into the long axes in descending order
and the remaining axes in ascending order. -/
theorem image_volume (A : Stretch.Map d) (U : Stretch.Domain d) (h : m+p=d) :
    vol (A '' U) = (∏ i ∈ Finset.range p, axis A (i+1)) *
      (∏ i : Fin m, axis A (d-i.val)) * vol U := by
  let L := A.toLinearEquiv.toLinearMap
  change vol (A.toContinuousLinearMap '' U) = _
  rw [Bounded.vol_image]
  change |LinearMap.det L| * vol U = _
  rw [← LinearMap.normDet_eq_abs_det,LinearMap.normDet_eq_prod_singularValues,
    finrank_euclideanSpace_fin,show Finset.range d = Finset.range (p+m) by
      rw [Nat.add_comm p m,h],Finset.prod_range_add]
  congr 2
  · rw [← Fin.prod_univ_eq_prod_range (fun i => L.singularValues (p+i))]
    refine Fintype.prod_equiv Fin.revPerm _ _ ?_
    intro i
    change L.singularValues (p+i.val) = L.singularValues (d - i.rev.val - 1)
    congr 1
    simp
    omega

theorem normalized_volume (a : Test d) (h : m+p=d) :
    vol a.D / (a.short^d * a.jacobian p) =
      (∏ i : Fin m, a.ratio (d-i.val)) * vol a.U := by
  have hs := a.short_pos
  have hj := a.jacobian_pos (show p ≤ d by omega)
  rw [div_eq_iff (by positivity : a.short^d * a.jacobian p ≠ 0),Test.D,image_volume a.A a.U h]
  have hp : a.jacobian p = (∏ i ∈ Finset.range p, axis a.A (i+1)) / a.short^p := by
    rw [Test.jacobian]
    simp only [Test.ratio, Finset.prod_div_distrib,Finset.prod_const,Finset.card_range]
  rw [hp]
  simp only [Test.ratio,Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rw [show a.short^d = a.short^m * a.short^p by rw [← pow_add,h]]
  field_simp

end Stacks.Splitting
