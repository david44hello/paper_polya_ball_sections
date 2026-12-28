-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.SmoothCluster
public import Stacks.RayModels

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Packets Stacks.Edges Metric
open scoped ContDiff ENNReal
namespace Stacks.Short
variable {d : ℕ} {σ : ℝ} {P : ℕ → Problem d σ}

theorem Problem.Uniform.derivatives (h : Problem.Uniform P) (hs : 0 < σ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j y, ‖fderiv ℝ (P j).cutoff y‖ ≤ C := by
  have hb : Controlled (fun j => (P j).cutoff) univ := by
    simpa only [one_mul] using Problem.control_cutoff hs h
      (χ := fun _ => (1:ℝ)) contDiff_const
  obtain ⟨B,hB⟩ := hb 1
  obtain ⟨N,hN⟩ := eventually_atTop.mp hB
  choose C hC using fun j => (isCompact_closedBall (0 : Euc d) 5).exists_bound_of_continuousOn
    ((P j).cutoff_smooth.continuous_fderiv (by simp)).continuousOn
  obtain ⟨M,hM⟩ := ((finite_Iio N).image C).bddAbove
  refine ⟨max 0 (max B M),le_max_left _ _,fun j y => ?_⟩
  rcases le_or_gt N j with hnj|hjn
  · specialize hN j hnj y (mem_univ y)
    rw [norm_iteratedFDeriv_one] at hN
    exact hN.trans ((le_max_left _ _).trans (le_max_right _ _))
  by_cases hy : y ∈ tsupport (P j).cutoff
  · have he : C j ≤ M := hM (mem_image_of_mem C hjn)
    exact (hC _ _ (ball_subset_closedBall ((P j).cutoff_support hs hy))).trans
      (he.trans ((le_max_right _ _).trans (le_max_right _ _)))
  rw [fderiv_of_notMem_tsupport ℝ hy,norm_zero]
  exact le_max_left _ _

theorem Problem.Uniform.test (h : Problem.Uniform P) (hs : 0 < σ) :
    TestFamily (fun j => (P j).cutoff) := by
  have ht j : tsupport (P j).cutoff ⊆ closedBall 0 5 :=
    ((P j).cutoff_support hs).trans ball_subset_closedBall
  have hb j x : |(P j).cutoff x ^ 2| ≤ 1 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact (P j).bound _
  refine ⟨fun j => ⟨(P j).cutoff_smooth,
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (ht j),subset_univ _⟩,
    fun j => (P j).cutoff_smooth.continuous.pow 2,hb,?_,?_⟩
  · intro j
    refine subset_trans (closure_mono ?_) (ht j)
    intro x hx hz
    exact hx (by simp [hz])
  obtain ⟨C,hC,hc⟩ := h.derivatives hs
  refine ⟨2*C,by positivity,fun j x y => ?_⟩
  have hl := convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (P j).cutoff_smooth.differentiable (by simp) z)
    (fun z _ => hc j z) (mem_univ y) (mem_univ x)
  rw [Real.norm_eq_abs,← dist_eq_norm] at hl
  have ha (z) : |(P j).cutoff z| ≤ 1 := by
    have hn := (le_abs_self _).trans (hb j z)
    exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩
  rw [sq_sub_sq,abs_mul,mul_assoc]
  exact mul_le_mul ((abs_add_le _ _).trans (by linarith [ha x,ha y])) hl
    (abs_nonneg _) zero_le_two

theorem Convergence.freq (H : Convergence P) (hs : 0 < σ) :
    Tendsto (fun j => (P j).freq) atTop atTop := by
  refine (H.high_local.const_mul_atTop hs).congr' (.of_forall fun j => ?_)
  exact mul_left_comm _ _ _

end Stacks.Short
