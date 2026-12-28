-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.LocalNash
public import Stacks.BoundedVolume

@[expose] public noncomputable section
open Drum MeasureTheory Set Filter Topology
namespace Stacks.LocalCount

variable {d : ℕ} {U : Set (Euc d)} {k : ℝ} {S : Patch.Spectrum U k}

/-- One resolvent step expressed on smooth approximants. -/
def Step (S : Patch.Spectrum U k) : Prop :=
  ∀ f ∈ testFunctions U, ∀ t : ℝ, 0 < t →
    ∃ u : ℕ → Euc d → ℝ, (∀ n, u n ∈ testFunctions U) ∧
      (∀ n, t * energy (u n) ≤ mass f + Bounded.margin n) ∧
      (∀ n, oneNorm (u n) ≤ oneNorm f + Bounded.margin n) ∧
      ∀ j, Tendsto (fun n => l2Inner (S.φ j) (u n)) atTop
        (𝓝 (l2Inner (S.φ j) f / (1+t*dirichletEig0 U j)))

def Bound (S : Patch.Spectrum U k) (A B : ℝ) : Prop :=
  ∀ f ∈ testFunctions U, low S f ≤ A * oneNorm f ^ 2 + B * mass f

theorem Bound.mono {A B C D : ℝ} (h : Bound S A B) (ha : A ≤ C) (hb : B ≤ D) :
    Bound S C D :=
  fun f hf => (h f hf).trans (add_le_add (mul_le_mul_of_nonneg_right ha (sq_nonneg _))
    (mul_le_mul_of_nonneg_right hb (integral_nonneg fun _ => sq_nonneg _)))

theorem iterate {A B t r : ℝ} (hs : Step S) (h : Bound S A B) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (ht : 0 < t) (hr : 0 < r) :
    Bound S ((1+t*k^2)^2 * (A + B * (unitBallVol d * r^d))) ((1+t*k^2)^2 * B / (t*r^2)) := by
  intro f hf
  obtain ⟨u,hu,he,h₁,h₂⟩ := hs f hf t ht
  let c := (1+t*k^2)^2
  let b := unitBallVol d * r^d
  have hp : 0 ≤ b := mul_nonneg ENNReal.toReal_nonneg (pow_pos hr d).le
  have hc : 0 ≤ c := sq_nonneg _
  let q := fun j => (l2Inner (S.φ j) f / (1+t*dirichletEig0 U j))^2
  have hl : low S f ≤ c * ∑ j ∈ S.active, q j := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hh := (S.mem_active j).mp hj
    have hg : 0 < 1 + t * dirichletEig0 U j :=
      add_pos one_pos (mul_pos ht (eigenvalue_pos S.dim S.domain j))
    have hi : 1 + t * dirichletEig0 U j ≤ 1+t*k^2 := by gcongr
    unfold q c
    rw [div_pow,← mul_div_assoc,le_div_iff₀ (sq_pos_of_pos hg),mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hg.le hi 2) (sq_nonneg _)
  have ht₀ : Tendsto (fun n => low S (u n)) atTop (𝓝 (∑ j ∈ S.active, q j)) :=
    tendsto_finsetSum _ fun j _ => (h₂ j).pow 2
  have hm : Tendsto (fun n => oneNorm f + Bounded.margin n) atTop (𝓝 (oneNorm f)) := by
    simpa using Bounded.margin_zero.const_add (oneNorm f)
  have hq : Tendsto (fun n => mass f + Bounded.margin n) atTop (𝓝 (mass f)) := by
    simpa using Bounded.margin_zero.const_add (mass f)
  have he' : (∑ j ∈ S.active, q j) ≤
      (A + B*b) * oneNorm f ^ 2 + B * (mass f / (t*r^2)) := by
    refine le_of_tendsto_of_tendsto' ht₀
      (((hm.pow 2).const_mul (A+B*b)).add ((hq.div_const (t*r^2)).const_mul B)) ?_
    intro n
    have hv := pow_le_pow_left₀ (oneNorm_nonneg _) (h₁ n) 2
    have hi := div_le_div_of_nonneg_right ((le_div_iff₀' ht).mpr (he n)) (sq_pos_of_pos hr).le
    rw [div_div] at hi
    have hmass : mass (u n) ≤ b * (oneNorm f + Bounded.margin n)^2 +
        (mass f + Bounded.margin n) / (t*r^2) :=
      (nash (hu n) hr).trans (add_le_add (mul_le_mul_of_nonneg_left hv hp) hi)
    exact (h _ (hu n)).trans ((add_le_add (mul_le_mul_of_nonneg_left hv ha)
      (mul_le_mul_of_nonneg_left hmass hb)).trans_eq (by ring))
  refine hl.trans ((mul_le_mul_of_nonneg_left he' hc).trans_eq ?_)
  unfold b c
  ring

end Stacks.LocalCount
