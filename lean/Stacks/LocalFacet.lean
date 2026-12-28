-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PolyReduction
public import Stacks.LocalArea
public import Stacks.LocalHeat

@[expose] public noncomputable section
open Drum Set MeasureTheory Filter Topology Metric
open scoped ENNReal
namespace Stacks.LocalCount
variable {d : ℕ} {r : ℝ}

theorem ball_volume (a : Euc d) (hr : 0 < r) :
    vol (ball a r) = r^d * unitBallVol d := by
  rw [vol,Measure.addHaar_ball_of_pos volume _ hr,finrank_euclideanSpace_fin,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
  rfl

theorem bulk {U : Set (Euc d)} (hb : Bornology.IsBounded U)
    {ψ : Euc d → ℝ} (hc : Continuous ψ) (hp : ∀ z, ψ z ^ 2 ≤ 1)
    {a : Euc d} (hr : 0 < r) (hs : tsupport ψ ⊆ ball a r) :
    (∫ z in U, ψ z ^ 2) ≤ r^d * unitBallVol d := by
  have hi : IntegrableOn (fun z => ψ z ^ 2) U :=
    ((hc.pow 2).continuousOn.integrableOn_compact hb.isCompact_closure).mono_set subset_closure
  rw [← ball_volume a hr]
  exact (Stretch.squared hp hi isOpen_ball.measurableSet hs
    (hb.subset inter_subset_left).measure_lt_top.ne).trans
    (measureReal_mono inter_subset_right isBounded_ball.measure_lt_top.ne)

end Stacks.LocalCount

namespace Stacks.Polytope
open LocalCount Slabs
variable {d M : ℕ} {k R r : ℝ}

theorem facet_bound (P : Body (d+1) M) (l : Fin P.n) {a : Euc (d+1)}
    {ψ : Euc (d+1) → ℝ} (hc : Continuous ψ) (hp : ∀ z, ψ z ^ 2 ≤ 1)
    (hr : 0 < r) (hs : tsupport ψ ⊆ ball a r) :
    (∫ z, ψ z ^ 2 ∂Facet.area P l) ≤ r^d * unitBallVol d := by
  rw [Facet.area,integral_map (Facet.point_continuous P l 0).measurable.aemeasurable
    (show Continuous (fun z => ψ z ^ 2) from hc.pow 2).aestronglyMeasurable]
  let F := Facet.chart P l
  have hle (y) : ψ (Facet.point P l 0 y)^2 ≤
      (ball (base F a) r).indicator (fun _ => (1:ℝ)) y := by
    by_cases hy : y ∈ ball (base F a) r
    · rw [indicator_of_mem hy]
      exact hp _
    rw [indicator_of_notMem hy]
    have hn : Facet.point P l 0 y ∉ tsupport ψ := by
      intro h
      have ht := (base_lipschitz F).dist_le_mul (Facet.point P l 0 y) a
      rw [NNReal.coe_one,one_mul] at ht
      have hh := ht.trans_lt (mem_ball.mp (hs h))
      rw [Facet.point,show Facet.chart P l = F from rfl,base_join] at hh
      exact hy hh
    simp [image_eq_zero_of_notMem_tsupport hn]
  have hi : Integrable ((ball (base F a) r).indicator (fun _ => (1:ℝ))) :=
    (integrable_indicator_iff isOpen_ball.measurableSet).mpr
      (integrableOn_const isBounded_ball.measure_lt_top.ne)
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) hi.integrableOn
    (.of_forall hle)).trans ?_
  rw [setIntegral_indicator isOpen_ball.measurableSet,setIntegral_const,smul_eq_mul,mul_one,
    ← ball_volume (base F a) hr]
  exact measureReal_mono inter_subset_right isBounded_ball.measure_lt_top.ne

theorem Sample.support {P : Body d M} (Q : Sample P k R) (i : Fin Q.net.n) :
    tsupport (Q.patches.ψ i) ⊆ ball (Q.net.c i) (Q.patches.g i) := by
  refine (Q.net.support i).trans (ball_subset_ball ?_)
  unfold Position.radii
  rw [← mul_assoc]
  exact mul_le_of_le_one_left (Q.H.g_pos _).le (by linarith [(factor_bounds Q.H.large).2.1])

theorem Sample.wall_bound {P : Body d M} (Q : Sample P k R) (i : Fin Q.net.n) :
    (∫ z, Q.patches.ψ i z ^ 2 ∂Q.patches.boundary) ≤
      (M:ℝ) * (Q.patches.g i ^ (d-1) * unitBallVol (d-1)) := by
  cases d with
  | zero => have := Q.H.x.hd; omega
  | succ d =>
    let f := fun z => Q.patches.ψ i z ^ 2
    have hc : Continuous f := (Q.net.smooth i).continuous.pow 2
    have he := tendsto_nhds_unique (Q.layer f hc) (Facet.layer_limit P hc)
    change (∫ z, f z ∂Q.μ) ≤ _
    rw [he,Facet.boundary,integral_finsetSum_measure (fun j _ => Facet.area_integrable P j hc)]
    have h (l : Fin P.n) := facet_bound P l (Q.net.smooth i).continuous
      (Q.net.bound i) (Q.patches.positive i) (Q.support i)
    refine (Finset.sum_le_sum fun l _ => h l).trans ?_
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.add_sub_cancel]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr P.bound)
      (mul_nonneg (pow_pos (Q.patches.positive i) _).le ENNReal.toReal_nonneg)

end Stacks.Polytope
