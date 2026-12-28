-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.WaveMass

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Metric Stacks.LocalCount
open scoped ENNReal
namespace Stacks.Patch.Spectrum

variable {d : ℕ} {D : Set (Euc d)} {k r : ℝ} {f : ℝ → ℝ}
  (S : Spectrum D k)

def root (D : Set (Euc d)) (j : ℕ) := Real.sqrt (dirichletEig0 D j)

def tail_sum (D : Set (Euc d)) (r : ℝ) (f : ℝ → ℝ) :=
  Summable (fun j : ℕ => |f (r * root D j)| * (1 + root D j) ^ d)

def diagonalTest (r : ℝ) (f : ℝ → ℝ) (x : Euc d) :=
  ∑' j, f (r * root D j) * S.φ j x ^ 2

def probe (r : ℝ) (f : ℝ → ℝ) (x : Euc d) (s : ℝ) :=
  ∑' j, f (r * root D j) * (⨍ y in closedBall x s, S.φ j y) ^ 2

theorem probe_bound {x : Euc d} {s : ℝ} (hs : 0 < s)
    (hu : closedBall x (2*s) ⊆ D) (j : ℕ) :
    (⨍ y in closedBall x s, S.φ j y) ^ 2 ≤ constant d * (1 + root D j)^d := by
  let T : Spectrum D (1 + root D j) := ⟨S.dim,S.domain,S.b,S.φ,S.basis⟩
  have hp : 0 ≤ root D j := Real.sqrt_nonneg _
  have hj : j ∈ T.active := (T.mem_active j).mpr
    ((Real.sqrt_le_left (by linarith : 0 ≤ 1 + root D j)).mp
      (show root D j ≤ 1 + root D j by linarith))
  have h := average_le (resolvent T) (by linarith) x hs hu
  exact (Finset.single_le_sum (f := fun l => (⨍ y in closedBall x s, T.φ l y)^2)
    (fun _ _ => sq_nonneg _) hj).trans h

theorem probe_limit (hf : tail_sum D r f) :
    ∀ᵐ x, x ∈ D → Tendsto (S.probe r f x) (𝓝[>] 0) (𝓝 (S.diagonalTest r f x)) := by
  have hav (j : ℕ) : ∀ᵐ z, Tendsto (fun s : ℝ => ⨍ y in closedBall z s, S.φ j y)
      (𝓝[>] 0) (𝓝 (S.φ j z)) := by
    filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average volume
      (mode_integrable S j).locallyIntegrable 1] with z hz
    exact hz (fun _ => z) (fun s => s) tendsto_id (by
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact mem_closedBall_self (mul_nonneg zero_le_one (show 0 < s from hs).le))
  filter_upwards [ae_all_iff.mpr hav] with x hx hd
  obtain ⟨δ,hδ,hin⟩ := Metric.isOpen_iff.mp S.domain.1 x hd
  unfold tail_sum at hf
  unfold probe diagonalTest
  apply tendsto_tsum_of_dominated_convergence (hf.mul_left (constant d))
    (fun j => ((hx j).pow 2).const_mul _)
  filter_upwards [Ioo_mem_nhdsGT (half_pos hδ)] with s hs j
  have h := S.probe_bound hs.1 ((closedBall_subset_ball (by linarith [hs.2])).trans hin) j
  rw [Real.norm_eq_abs,abs_mul,abs_pow,sq_abs,mul_left_comm (constant d)]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

end Stacks.Patch.Spectrum
