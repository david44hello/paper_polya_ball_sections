-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PacketInside

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.FreeWave Stacks.Edges Stacks.Patch.Spectrum
open scoped RealInnerProductSpace FourierTransform
namespace Stacks.Packets
variable {d : ℕ} {D : Set (Euc d)} {k : ℝ} (S : Patch.Spectrum D k)
    {v : Euc d → ℝ} {f : ℝ → ℝ} {a : ℝ}
open Band
variable {w : Euc d} {q s : ℝ}
open Stacks.Polytope Metric
variable {ω : Direction d} {g : ℝ → ℝ} {b : ℝ}

variable {M : ℕ} {P : ℕ → Body d M} {Q : ℕ → ℝ} {c : Euc d} {δ A : ℝ}

variable {V : ℕ → Euc d → ℝ} {r : ℕ → ℝ}

variable (T : ∀ j, Patch.Spectrum (P j).region (Q j))


theorem probe_sum {ρ : ℝ} (hf : tail_sum D ρ f) {x : Euc d} {s : ℝ} (hs : 0 < s)
    (hu : closedBall x (2*s) ⊆ D) :
    Summable (fun j => f (ρ * root D j) * (⨍ y in closedBall x s, S.φ j y)^2) := by
  apply Summable.of_norm_bounded (hf.mul_left (LocalCount.constant d))
  intro j
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg (⨍ y in closedBall x s, S.φ j y)),
    mul_left_comm (LocalCount.constant d)]
  exact mul_le_mul_of_nonneg_left (S.probe_bound hs hu j) (abs_nonneg _)

theorem probe_dominated {ρ : ℝ} (hf : tail_sum D ρ f) (hg : tail_sum D ρ g)
    (hh : ∀ t, |f t| ≤ 2*g t) {x : Euc d} {s : ℝ} (hs : 0 < s)
    (hu : closedBall x (2*s) ⊆ D) : |S.probe ρ f x s| ≤ 2 * S.probe ρ g x s := by
  have hi := probe_sum S hf hs hu
  have hj := probe_sum S hg hs hu
  unfold Patch.Spectrum.probe
  rw [← Real.norm_eq_abs,← tsum_mul_left]
  refine (norm_tsum_le_tsum_norm hi.norm).trans
    (Summable.tsum_le_tsum (fun j => ?_) hi.norm (hj.mul_left 2))
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg (⨍ y in closedBall x s, S.φ j y)),
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hh _) (sq_nonneg _)

theorem diagonal_dominated {ρ : ℝ} (hf : tail_sum D ρ f) (hg : tail_sum D ρ g)
    (hh : ∀ t, |f t| ≤ 2*g t) :
    ∀ᵐ x, x ∈ D → |S.diagonalTest ρ f x| ≤ 2 * S.diagonalTest ρ g x := by
  filter_upwards [S.probe_limit hf,S.probe_limit hg] with x hx hy hu
  obtain ⟨δ,hδ,hd⟩ := isOpen_iff.mp S.domain.1 x hu
  refine le_of_tendsto_of_tendsto (hx hu).abs ((hy hu).const_mul 2) ?_
  filter_upwards [Ioo_mem_nhdsGT (half_pos hδ)] with s hs
  exact probe_dominated S hf hg hh hs.1 ((closedBall_subset_ball (by linarith [hs.2])).trans hd)

theorem guard_dominated (H : Guard f a g b) (hq : 0 < q) :
    ∀ᵐ x, |normalized S f q x| ≤ 2 * normalized S g q x := by
  have hg := LocalCount.summable_mode S zero_lt_one ((H.bound.test q).decay (H.bound.edge_rapid _))
  have hf := LocalCount.summable_mode S zero_lt_one ((H.test.test q).decay (H.test.edge_rapid _))
  filter_upwards [diagonal_dominated S hf hg (edge_domination H.le q)] with x hx
  by_cases hm : x ∈ D
  · rw [normalized,normalized,abs_div,abs_of_pos (pow_pos hq _),← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hx hm) (by positivity)
  simp only [normalized_off S _ _ hm,abs_zero,mul_zero,le_refl]

end Stacks.Packets
