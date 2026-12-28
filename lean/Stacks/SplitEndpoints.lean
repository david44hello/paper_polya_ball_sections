-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Stacks.BoundedVolume
public import Stacks.StretchAxes
public import Stacks.SplitBoxes
public import Stacks.Infimum

@[expose] public noncomputable section
open Drum MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace ContDiff
namespace Stacks.Splitting
open Stretch

variable {m p d : ℕ} {U : Set (Euc d)} {x : ℕ → Test d}


open Infimum
variable {k : ℝ}

/-- All finite directions, including their orientation, are held fixed
while the long coordinates are stretched. -/
theorem exact_ray (hb : Comparisons d) (hu : Smooth U) (F : Frame d) (hk : 0 < k) :
    Tendsto (fun n => (ray F hu.1 hk n).deficit) atTop (𝓝 (F.profile U k)) := by
  have hf : Tendsto (fun j => (ray F hu.1 hk j).freq) atTop (𝓝 k) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [ray_large F] with j hj
    rw [Test.freq, ray, scalar_short _ _ _ _ hj, one_mul]
    rfl
  have hm : ∀ᶠ j in atTop, (∀ _ : Fin F.p, 0 < scale j) ∧ ∀ (v : Euc F.m) (w : Euc F.p),
      ‖Bounded.normalized (ray F hu.1 hk j) (F.chart (v,w))‖^2 =
        ‖v‖^2 + ∑ i : Fin F.p, (scale j)^2 * (w i)^2 := by
    filter_upwards [ray_large F] with j hj
    refine ⟨fun _ => scale_pos j,fun v w => ?_⟩
    rw [Bounded.normalized,ray,scalar_short _ _ _ _ hj,inv_one,one_smul]
    change ‖(coords F.dim).symm
      ((ContinuousLinearEquiv.refl ℝ (Euc F.m)).prodCongr (magnify _ _ (scale_pos j))
        (F.chart.symm (F.chart (v,w))))‖^2 = _
    rw [ContinuousLinearEquiv.symm_apply_apply]
    change ‖(coords F.dim).symm (v,scale j • w)‖^2 = _
    rw [coords_norm F.dim,ContinuousLinearEquiv.apply_symm_apply]
    simp only [EuclideanSpace.norm_sq_eq,PiLp.smul_apply,smul_eq_mul,Real.norm_eq_abs,
      sq_abs,mul_pow]
  obtain ⟨B⟩ := hb _ U F k (ray_limit F hu hk) hk hf (fun _ => F.chart)
    (fun n _ => scale n) (fun _ => tendsto_const_nhds) (fun _ => scale_limit) hm
  have hc : Tendsto (fun n => count (strip F U univ (scale n)) k / (scale n)^F.p)
      atTop (𝓝 (F.model U k)) := by
    refine B.limit.congr' (Eventually.of_forall fun n => ?_)
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,strip_univ _ _ (scale_pos n)]
    rfl
  unfold Frame.profile
  refine ((hc.div_const _).const_sub _ |>.const_mul _).congr' ?_
  filter_upwards [ray_large F] with n hn
  exact (scalar_deficit F hu.1 hk _ hn).symm

/-- At the infinite-frequency endpoint the same oriented profile tends to
the projected boundary coefficient. The surface change of variables is
stated separately in the hypothesis `LinearArea`. -/
theorem exact_edge (tr : LocalPatches d) (hb : Comparisons d) (ar : LinearArea d)
    (hu : Smooth U) {f : Euc d → ℝ} (hf : Defines U f) (F : Frame d)
    {a : ℕ → ℝ} (ha : ∀ j, 0 < a j) (ht : Tendsto a atTop atTop) :
    Tendsto (fun j => F.profile U (a j)) atTop (𝓝 (edge F U f)) := by
  have h (j : ℕ) : ∃ i, j ≤ i ∧
      |(ray F hu.1 (ha j) i).deficit - F.profile U (a j)| < 1 / ((j : ℝ) + 1) := by
    obtain ⟨i,hi,hd⟩ := ((eventually_ge_atTop j).and
      (Metric.tendsto_nhds.mp (exact_ray hb hu F (ha j)) (1/((j:ℝ)+1)) (by positivity))).exists
    exact ⟨i,hi,by rwa [Real.dist_eq] at hd⟩
  choose i hi hi' using h
  have hv := scalar_high tr ar hu hf F (fun j => scale_pos (i j)) ha
    (scale_limit.comp (tendsto_atTop_mono hi tendsto_id)) ht
  have hd : Tendsto (fun j => (ray F hu.1 (ha j) (i j)).deficit - F.profile U (a j))
      atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hε] with j hj
    rw [Real.dist_eq, sub_zero]
    exact (hi' j).trans hj
  have hv' : Tendsto (fun j => (ray F hu.1 (ha j) (i j)).deficit) atTop (𝓝 (edge F U f)) := hv
  simpa only [sub_zero,sub_sub_cancel] using hv'.sub hd

end Stacks.Splitting
