-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Model

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

variable {d : ℕ}

def variation (U : Set (Euc d)) : ℝ≥0∞ :=
  ⨆ φ : {φ : Euc d → Euc d // ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ ∀ x, ‖φ x‖ ≤ 1},
    ENNReal.ofReal (∫ x in U, ∑ i : Fin d, pd i (fun y => φ.val y i) x)

/-- Inhomogeneous capacity at length h on the smooth core. -/
def cap (h : ℝ) (K : Set (Euc d)) : ℝ :=
  sInf {c : ℝ | ∃ v ∈ testFunctions (Set.univ : Set (Euc d)),
    (∃ O : Set (Euc d), IsOpen O ∧ K ⊆ O ∧ ∀ x ∈ O, 1 ≤ v x) ∧
    c = mass v + h ^ 2 * energy v}

def gaussianAverage (U : Set (Euc d)) (h : ℝ) (x : Euc d) : ℝ :=
  (∫ y in U, Real.exp (-(‖x - y‖ ^ 2) / (2 * h ^ 2))) /
    ((Real.sqrt (2 * Real.pi) * h) ^ d)

def cracks (U : Set (Euc d)) (h τ : ℝ) : Set (Euc d) :=
  Uᶜ ∩ {x | 1 / 2 + τ ≤ gaussianAverage U h x}

def crackCost (U : Set (Euc d)) (h τ : ℝ) : ℝ :=
  cap h (cracks U h τ)

def translation (U : Set (Euc d)) (r : ℝ) : ℝ :=
  let ball := Metric.ball (0 : Euc d) 1
  (∫ z in ball, shiftGap U (r • z)) /
    (r * (∫ z in ball, |if hd : 0 < d then z ⟨0, hd⟩ else 0|))

def sizeAtOne (U : Set (Euc d)) : ℝ := translation U 1

def Flat (U : ℕ → Set (Euc d)) : Prop :=
  ∀ r : ℝ, 0 < r → Tendsto (fun i => translation (U i) r / sizeAtOne (U i)) atTop (𝓝 1)

def surfaceCoeff (d : ℕ) (σ : ℝ) : ℝ :=
  weylConst σ (d - 1) / (4 * weylConst σ d)

/-- An extended-real lower limit bound, including the possibility of positive infinity. -/
def Lower {ι : Type*} (l : Filter ι) (f : ι → ℝ) (c : ℝ) : Prop :=
  ∀ a : ℝ, a < c → ∀ᶠ i in l, a ≤ f i

def FixedCracks (U : Set (Euc d)) : Prop :=
  ∀ τ : ℝ, 0 < τ → τ < 1 / 2 →
    Tendsto (fun h => crackCost U h τ / h) (𝓝[>] 0) (𝓝 0)

def SmallCracks (U : ℕ → Set (Euc d)) : Prop :=
  ∀ τ : ℝ, 0 < τ → τ < 1 / 2 →
    Tendsto (fun i => crackCost (U i) 1 τ / sizeAtOne (U i)) atTop (𝓝 0)

inductive Heat where
  | trace | content | resolvent

def Heat.value (q : Heat) (U : Set (Euc d)) (t : ℝ) : ℝ :=
  match q with
  | .trace => traceLoss U t
  | .content => contentLoss U t
  | .resolvent => loss U t

def Heat.coeff (q : Heat) (t : ℝ) : ℝ :=
  match q with
  | .trace => Real.sqrt (Real.pi * t) / 2
  | .content => 2 * Real.sqrt t / Real.sqrt Real.pi
  | .resolvent => Real.sqrt t

def normHeat (U : ℕ → Set (Euc d)) (q : Heat) (t : ℝ) (i : ℕ) : ℝ :=
  q.value (U i) t / (q.coeff t * sizeAtOne (U i))

def normSpectral (U : ℕ → Set (Euc d)) (σ E : ℝ) (i : ℕ) : ℝ :=
  Real.sqrt E * deficit (U i) σ E / sizeAtOne (U i)

/-- A common positive lower coefficient for the excess in all four estimates.
The error, in units of M, can be made arbitrarily small. -/
def Quantitative (U : ℕ → Set (Euc d)) (t E σ τ c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
    let m := sizeAtOne (U i)
    let lower := c * crackCost (U i) 1 τ - ε * m
    (∀ q : Heat, lower ≤ q.value (U i) t - q.coeff t * m) ∧
    lower ≤ deficit (U i) σ E - surfaceCoeff d σ * m / Real.sqrt E

def MovingLimits (U : ℕ → Set (Euc d)) : Prop :=
  (∀ q : Heat, ∀ t : ℝ, 0 < t → Lower atTop (normHeat U q t) 1) ∧
  (∀ σ E : ℝ, 0 < σ → 0 < E → Lower atTop (normSpectral U σ E) (surfaceCoeff d σ)) ∧
  (∀ q : Heat, ∀ t : ℝ, 0 < t →
    (Tendsto (normHeat U q t) atTop (𝓝 1) ↔ SmallCracks U)) ∧
  (∀ σ E : ℝ, 0 < σ → 0 < E →
    (Tendsto (normSpectral U σ E) atTop (𝓝 (surfaceCoeff d σ)) ↔ SmallCracks U))

def SharpAt {ι : Type*} (l : Filter ι) (f : ι → ℝ) (c : ℝ) (Q : Prop) : Prop :=
  Lower l f c ∧ (Tendsto f l (𝓝 c) ↔ Q)

def FixedLimits (U : Set (Euc d)) : Prop :=
  let P := (variation U).toReal
  (∀ q : Heat, SharpAt (𝓝[>] 0) (fun h => q.value U (h ^ 2) / h)
    (q.coeff 1 * P) (FixedCracks U)) ∧
  ∀ σ : ℝ, 0 < σ → SharpAt (𝓝[>] 0) (fun h => deficit U σ (h ^ 2)⁻¹ / h)
    (surfaceCoeff d σ * P) (FixedCracks U)

def TruncatedHalfSpace (S K : Set (Euc d)) (L δ : ℝ) : Prop :=
  ∀ x ∈ K, ∃ n : Euc d, ‖n‖ = 1 ∧
    Metric.ball x L ∩ {y | -δ < ⟪y - x, n⟫} ⊆ S

def obstacleCost (S U : Set (Euc d)) (σ : ℝ) : ℝ := riesz S σ 1 - riesz U σ 1

def baseRank (U : Set (Euc d)) : ℝ := weylConst 0 d * vol U

def correctionRatio (U : Set (Euc d)) (x : ℝ) : ℝ :=
  surfaceCoeff d 0 * sizeAtOne U / (vol U * Real.sqrt (predict U x))

def boundaryShift (U : Set (Euc d)) (P x : ℝ) : ℝ :=
  weylConst 0 (d - 1) * P * predict U x ^ (((d : ℝ) - 1) / 2) / 4

def LocalGain (U : Set (Euc d)) (ε : ℝ) (j : ℕ) : Prop :=
  let b := predict U (j * (1 + (1 - ε) * correctionRatio U j))
  (j : ℝ) * correctionRatio U j = boundaryShift U (sizeAtOne U) j ∧
  b < dirichletEig U j ∧ ∀ E ∈ Set.Icc (predict U j) b, ∀ σ : ℝ, 0 ≤ σ →
    riesz U σ E < discrete U σ E ∧
    (σ ≤ 1 → ε / 8 * surfaceCoeff d σ * sizeAtOne U * E ^ (-(1 : ℝ) / 2) ≤ deficit U σ E)

def LocalBlocks (U : Set (Euc d)) (b ε : ℝ) : Prop :=
  let N := baseRank U
  Blocks N (b * N) (ε * N * correctionRatio U (b * N) / 16)
    (ε * (b - 1) * N / 4096) (LocalGain U ε)

def Ranks (U : Set (Euc d)) (b ε N : ℝ) : Prop :=
  ∃ s : Finset ℕ, ε * (b - 1) * N / 8192 ≤ s.card ∧
    ∀ j ∈ s, N ≤ j ∧ (j : ℝ) ≤ b * N ∧
      predict U (j + (1 - ε) * boundaryShift U (variation U).toReal j) < dirichletEig U j

end Drum
end
