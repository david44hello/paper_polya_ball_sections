-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.WallMeasure

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Slabs Stacks.WallCos Stacks.Edges
open scoped ENNReal RealInnerProductSpace
namespace Stacks.Polytope.Sample.Window
variable {d M : ℕ} {P : Body (d+1) M} {k R : ℝ} {Q : Sample P k R} {i : Fin Q.net.n}
  (A : Q.Window i)

def depth (z : Euc (d+1)) := P.gap A.j z / Q.radius i
def ordinate (ξ : Euc (d+1)) := height A.F ξ

theorem depth_cont : Continuous A.depth := (P.gap_continuous A.j).div_const _

theorem ordinate_cont : Continuous A.ordinate :=
  ((WithLp.prod_continuous_ofLp 2 (Euc d) ℝ).comp A.F.symm.continuous).snd

def weighted (Q : Sample P k R) (i : Fin Q.net.n) :=
  (volume.restrict P.region).withDensity fun z => ENNReal.ofReal (Q.net.ψ i z ^ 2)

/-- The inward depth distribution of the cutoff is the rescaled normal
profile, including on a patch where the model wall lies outside the support. -/
theorem push :
    (weighted Q i).map A.depth = ENNReal.ofReal (Q.radius i ^ (d+1)) •
      ((volume.restrict (Ioi (0 : ℝ))).withDensity (fun t => ENNReal.ofReal (A.W t))) := by
  ext I hi
  have hm := hi.preimage A.depth_cont.measurable
  have hu := hm.inter P.isOpen.measurableSet
  have hh := hi.inter (measurableSet_Ioi (a := (0:ℝ)))
  have hf : volume (A.depth ⁻¹' I ∩ P.region) < ⊤ :=
    measure_lt_top_mono inter_subset_right P.bounded.measure_lt_top
  have he := A.slices hu hf hh (by
    intro u h
    rw [mem_inter_iff,mem_preimage,mem_inter_iff,mem_Ioi,A.on_support h,depth,A.gap,
      mul_div_cancel_left₀ _ (Q.radius_pos i).ne'])
  have hv := (A.regular.1.continuous.integrable_of_hasCompactSupport (μ := volume) A.regular.2).integrableOn
    (s := I ∩ Ioi 0)
  rw [Measure.map_apply A.depth_cont.measurable hi,weighted,withDensity_apply _ hm,
    Measure.restrict_restrict hm,smul_apply,smul_eq_mul,withDensity_apply _ hi,
    Measure.restrict_restrict hi,← ofReal_integral_eq_lintegral_ofReal (Q.net.integrableOn i _ _ hf)
      (.of_forall fun _ => sq_nonneg _),← ofReal_integral_eq_lintegral_ofReal hv
      (.of_forall A.W_nonneg),he,ENNReal.ofReal_mul (pow_pos (Q.radius_pos i) _).le]

theorem profile_integral {h : ℝ → ℝ} (hc : Continuous h) :
    (∫ z in P.region, Q.net.ψ i z^2 * h (A.depth z)) =
      Q.radius i ^ (d+1) * ∫ t in Ioi 0, A.W t * h t := by
  have he := integral_map (μ := weighted Q i) A.depth_cont.measurable.aemeasurable
    hc.aestronglyMeasurable
  rw [A.push,integral_smul_measure,ENNReal.toReal_ofReal (pow_pos (Q.radius_pos i) _).le,
    integral_withDensity_eq_integral_toReal_smul A.regular.1.continuous.measurable.ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top),weighted,
    integral_withDensity_eq_integral_toReal_smul (show Measurable (fun z => Q.net.ψ i z^2) from ((Q.net.smooth i).continuous.pow 2).measurable).ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)] at he
  simpa only [smul_eq_mul,fun x => ENNReal.toReal_ofReal (A.W_nonneg x),
    fun x => ENNReal.toReal_ofReal (sq_nonneg (Q.net.ψ i x))] using he.symm

end Stacks.Polytope.Sample.Window
