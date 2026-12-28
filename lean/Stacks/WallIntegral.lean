-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.WallChart

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Stacks.Slabs

namespace Stacks.Polytope.Sample.Window
variable {d M : ℕ} {P : Body (d+1) M} {k R : ℝ} {Q : Sample P k R}
  {i : Fin Q.net.n} (A : Q.Window i)

/-- Integrate on the physical patch by the inward normal variable in
units of the disjoint-ball radius. Only the support needs a wall chart. -/
theorem slices {V : Set (Euc (d+1))} {I : Set ℝ} (hm : MeasurableSet V)
    (hf : volume V < ⊤) (hi : MeasurableSet I)
    (hh : ∀ u, Q.test i u ≠ 0 → (Q.net.point i u ∈ V ↔ height A.F u + A.a ∈ I)) :
    (∫ z in V, Q.net.ψ i z ^ 2) =
    Q.radius i ^ (d+1) * ∫ t in I, A.W t := by
  let f := V.indicator (fun z => Q.net.ψ i z ^ 2)
  let g := f ∘ Q.net.point i
  have h₁ : Integrable f := (Q.net.integrableOn i _ _ hf).integrable_indicator hm
  have h₂ : Integrable g := (h₁.comp_add_left (Q.net.c i)).comp_smul (Q.radius_pos i).ne'
  have hscale : (∫ z, g z) = (Q.radius i ^ (d+1))⁻¹ * ∫ z, f z := by
    change (∫ z : Euc (d+1), f (Q.net.c i + Q.radius i • z)) = _
    rw [Measure.integral_comp_smul volume (fun z => f (Q.net.c i + z)),
      integral_add_left_eq_self,finrank_euclideanSpace_fin,
      abs_of_pos (inv_pos.mpr (pow_pos (Q.radius_pos i) _)),smul_eq_mul]
  have hp : MeasurePreserving (Slabs.join A.F) (volume.prod volume) volume := join_preserving A.F
  have he : MeasurableEmbedding (Slabs.join A.F) :=
    A.F.toHomeomorph.measurableEmbedding.comp (MeasurableEquiv.toLp 2 (Euc d × ℝ)).measurableEmbedding
  have hw : (∫ z, g z) = ∫ t in I, A.W t := by
    rw [← hp.integral_comp he g, integral_prod_symm (fun p => g (Slabs.join A.F p)) (hp.integrable_comp_of_integrable h₂),
      ← integral_indicator hi, ← integral_add_right_eq_self (I.indicator A.W) A.a]
    refine integral_congr_ae (.of_forall fun t => ?_)
    have h (x : Euc d) : g (Slabs.join A.F (x,t)) =
        I.indicator (fun _ => Q.test i (Slabs.join A.F (x,t)) ^ 2) (t+A.a) := by
      let u := Slabs.join A.F (x,t)
      change V.indicator (fun z => Q.net.ψ i z ^ 2) (Q.net.point i u) =
        I.indicator (fun _ => Q.test i u ^ 2) (t+A.a)
      by_cases hx : Q.test i u = 0
      · simp only [indicator,show Q.net.ψ i (Q.net.point i u) = 0 from hx,hx,sq,zero_mul,ite_self]
      have hz := hh u hx
      rw [show height A.F u = t from height_join _ _ _] at hz
      by_cases he' : t+A.a ∈ I
      · rw [indicator_of_mem (hz.mpr he'),indicator_of_mem he']
        rfl
      rw [indicator_of_notMem (mt hz.mp he'),indicator_of_notMem he']
    simp_rw [h]
    by_cases ht : t+A.a ∈ I
    · simp only [indicator_of_mem ht,W,add_sub_cancel_right]
    simp only [indicator_of_notMem ht,integral_zero]
  rw [← hw,hscale,mul_inv_cancel_left₀ (pow_ne_zero _ (Q.radius_pos i).ne'),integral_indicator hm]

theorem bulk :
    (∫ z in P.region, Q.net.ψ i z ^ 2) = Q.radius i ^ (d+1) * ∫ t in Ioi 0, A.W t :=
  A.slices P.isOpen.measurableSet P.bounded.measure_lt_top measurableSet_Ioi
    fun _ hu => A.on_support hu

theorem surface (hc : Continuous A.W) :
    (∫ z, Q.net.ψ i z ^ 2 ∂Q.μ) = Q.radius i ^ d * A.W 0 := by
  have hr := Q.radius_pos i
  have ht : Tendsto (fun t : ℝ => t * Q.radius i) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · have hi : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using hi.mul_const (Q.radius i)
    filter_upwards [self_mem_nhdsWithin] with t h
    exact mul_pos h hr
  have h := (Q.layer (fun z => Q.net.ψ i z ^ 2) ((Q.net.smooth i).continuous.pow _)).comp ht
  have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 0)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  apply tendsto_nhds_unique h
  apply (hd.tendsto_slope_zero_right.const_mul (Q.radius i ^ d)).congr'
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  have he := A.slices (P.layer_measurable (t * Q.radius i))
    (P.bounded.subset (P.layer_subset _)).measure_lt_top measurableSet_Ioc
    (fun _ hu => A.one_layer (mul_lt_of_lt_one_left hr ht.2) hu)
  simp only [Function.comp_apply,zero_add,intervalIntegral.integral_same,sub_zero,
    smul_eq_mul,he,mul_div_cancel_right₀ _ hr.ne',intervalIntegral.integral_of_le ht.1.le]
  rw [pow_succ]
  field_simp

end Stacks.Polytope.Sample.Window
