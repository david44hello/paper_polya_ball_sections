-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Surface
public import Drum.Defs.Phase

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

-- Numbered results in this file refer to the companion paper on Riesz means from order 19/20.
/-- Lemma 3.1, including optimality for each a. -/
def SharpMultiplier : Prop :=
  ∀ a : ℝ, 1 ≤ a →
  (∀ δ : ℝ, 0 ≤ δ → (a + 2) / 12 * δ ^ 2 ≤ (multiplier a δ)⁻¹ - 1) ∧
  (∀ c : ℝ, (∀ δ : ℝ, 0 ≤ δ → c * δ ^ 2 ≤ (multiplier a δ)⁻¹ - 1) → c ≤ (a + 2) / 12)

/-- Theorem 3.2. -/
def HeatComparison : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ {U : Set (Euc d)}, IsFiniteVolOpen U →
    ∀ {k σ : ℝ}, 0 < k → 1 ≤ σ →
    loss U (timeScale d σ k) ≤ freq U σ k ∧
    (∀ r : ℝ, 0 < r → freq U σ k ≤ (1 + 6 * timeScale d σ k / r) * loss U r) ∧
    freq U σ k ≤ 7 * loss U (timeScale d σ k)

/-- Corollary 3.3. -/
def HeatTraceComparison : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ {U : Set (Euc d)}, IsFiniteVolOpen U →
    ∀ {t : ℝ}, 0 < t →
      loss U (t / 6) ≤ traceLoss U t ∧ traceLoss U t ≤ 7 * loss U (t / 6)

/-- Lemma 4.1. The constant is uniform over domains and unit vectors. -/
def TranslationBound : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ c : ℝ, 0 < c ∧
    ∀ (U : Set (Euc d)), IsOpen U → volume U < ⊤ →
      ∀ e : Euc d, ‖e‖ = 1 → ∀ E : ℝ, 0 < E →
      -c * E ^ ((d : ℝ) / 2) * transverseGap U e E ≤ countGap U E

/-- Lemma 5.1. -/
def CountError : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → countConstant d < 58 ∧
    ∀ {U : Set (Euc d)}, IsFiniteVolOpen U → ∀ {E : ℝ}, 0 < E → E ≤ 1 →
    -countConstant d * weylConst 0 d * E ^ (((d : ℝ) - 1) / 2) * freq U 1 1 ≤ countGap U E

/-- Theorem 6.1. -/
def BelowOne : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ {U : Set (Euc d)}, IsFiniteVolOpen U →
    ∀ {k σ : ℝ}, 0 < k → 19 / 20 ≤ σ → σ ≤ 1 →
      0 < loss U (timeScale d 1 k) / 100 ∧
      loss U (timeScale d 1 k) / 100 ≤ freq U 1 k / 100 ∧ freq U 1 k / 100 ≤ freq U σ k

/-- Theorem 1.1. -/
def StrictBound : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ {U : Set (Euc d)}, IsFiniteVolOpen U →
    ∀ {k σ : ℝ}, 0 < k → 19 / 20 ≤ σ →
      rieszMean σ U (k ^ 2) < weylConst σ d * vol U * k ^ ((d : ℝ) + 2 * σ)

/-- Theorem 7.1. -/
def DiscreteComparison : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → ∀ {U : Set (Euc d)}, IsFiniteVolOpen U →
    ∀ {k σ : ℝ}, 0 < k → 19 / 20 ≤ σ →
      riesz U σ (k ^ 2) ≤ discrete U σ (k ^ 2) ∧
      (predict U 1 < k ^ 2 → riesz U σ (k ^ 2) < discrete U σ (k ^ 2))

/-- Lemma 8.2 in the form of a witness for the lower bound on the strict negative index. -/
def FreeEnds : Prop :=
  ∀ {m : ℕ} (R : Mat m), R.PosDef → ∀ (L : ℝ → Mat m) (b : ℝ), 0 < b →
    ContinuousOn L (Set.Icc 0 b) → (∀ t ∈ Set.Icc 0 b, (L t).IsHermitian) →
    ∃ n : ℕ, NegativeSpace b L n ∧ (∫ t in (0 : ℝ)..b, phaseBound R L t) ≤ Real.pi * n

/-- Theorem 8.1. -/
def StrictCountBound : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ {U : Set (Euc d)}, IsFiniteVolOpen U → ∀ {k : ℝ}, 0 < k →
    weylConst 0 d * vol U * k ^ d - strictCount U (k ^ 2) ≤
      32 * weylConst 0 d * k ^ d * loss U (timeScale d 1 k)

/-- Corollary 8.3. -/
def SignedBound : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ {U : Set (Euc d)}, IsFiniteVolOpen U →
    ∀ {k σ : ℝ}, 0 < k → 0 ≤ σ →
    -616 * loss U (timeScale d σ k) ≤ freq U σ k ∧ freq U σ k ≤ 32 * loss U (timeScale d σ k)

/-- Theorem 9.1. -/
def RankBlocks : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → ∀ {U : Set (Euc d)}, IsFiniteVolOpen U →
    ∀ {N : ℝ}, 2 ^ 24 ≤ N → N ^ (-(1 : ℝ) / d) / 640 ≤ eta U N ∧
      Blocks N (16 * N) (N * eta U N / 2) (N / 3200) (Gain U (eta U N))

/-- Proposition A5.1, with separate upper bounds. -/
def Obstacle : Prop :=
  ∀ d : ℕ, 2 ≤ d →
    (∀ δ : ℝ, 0 < δ → ∃ L c : ℝ, 1 < L ∧ 0 < c ∧
      ∀ S U K : Set (Euc d), IsFiniteVolOpen S → IsOpen U → U ⊆ S →
      IsCompact K → K ⊆ S \ U → TruncatedHalfSpace S K L δ →
      ∀ σ : ℝ, 0 < σ →
        c * σ * (2 : ℝ) ^ (-max (σ - 1) 0) * cap 1 K ≤ obstacleCost S U σ) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ S K : Set (Euc d), IsFiniteVolOpen S → IsCompact K → K ⊆ S →
      ∀ σ : ℝ, 0 < σ →
      (1 ≤ σ → obstacleCost S (S \ K) σ ≤ C * cap 1 K) ∧
      (σ < 1 → obstacleCost S (S \ K) σ ≤ C * cap 1 K ^ σ * (loss S 1 + cap 1 K) ^ (1 - σ)))

/-- Theorem A1.2. All four sharp constants and the equivalence at each single parameter. -/
def MovingBoundary : Prop :=
  ∀ d : ℕ, 2 ≤ d →
    (∀ U : ℕ → Set (Euc d), (∀ i, IsFiniteVolOpen (U i)) → Flat U → MovingLimits U) ∧
    (∀ t E σ τ : ℝ, 0 < t → 0 < E → 0 < σ → 0 < τ → τ < 1 / 2 →
      ∃ c : ℝ, 0 < c ∧ ∀ U : ℕ → Set (Euc d), (∀ i, IsFiniteVolOpen (U i)) →
        Flat U → Quantitative U t E σ τ c)

/-- Theorem A1.1. -/
def FixedBoundary : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → ∀ {U : Set (Euc d)}, IsFiniteVolOpen U →
    variation U < ⊤ → FixedLimits U

/-- Theorem A7.1. -/
def MovingRanks : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → ∀ {U : ℕ → Set (Euc d)}, (∀ i, IsFiniteVolOpen (U i)) → Flat U →
    ∀ {b ε : ℝ}, 1 < b → 0 < ε → ε < 1 / 2 → ∀ᶠ i in atTop, LocalBlocks (U i) b ε

/-- Corollary A7.2. -/
def FixedRanks : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → ∀ {U : Set (Euc d)}, IsFiniteVolOpen U → variation U < ⊤ →
    ∀ {b ε : ℝ}, 1 < b → 0 < ε → ε < 1 / 2 → ∀ᶠ N : ℝ in atTop, Ranks U b ε N

end Drum
end
