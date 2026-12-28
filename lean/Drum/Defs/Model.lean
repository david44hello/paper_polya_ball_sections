-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Core
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Finset.Interval
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical


variable {d : ℕ}

/-- The strict count used only for the lower count bound. -/
def strictCount (U : Set (Euc d)) (E : ℝ) : ℕ :=
  if U = ∅ then 0 else Set.ncard {j : ℕ | dirichletEig0 U j < E}

/-- Riesz sums, including the closed count at zero order. -/
def riesz (U : Set (Euc d)) (σ E : ℝ) : ℝ :=
  if σ = 0 then dirichletCount U E else rieszMean σ U E

def predict (U : Set (Euc d)) (x : ℝ) : ℝ :=
  (x / (weylConst 0 d * vol U)) ^ ((2 : ℝ) / d)

/-- The predictions are indexed by positive integers and counted with equality. -/
def discrete (U : Set (Euc d)) (σ E : ℝ) : ℝ :=
  if σ = 0 then (Set.ncard {j : ℕ | 1 ≤ j ∧ predict U j ≤ E} : ℝ)
  else ∑' j : ℕ, (max (E - predict U ((j : ℝ) + 1)) 0) ^ σ

/-- Deficits in volume units at energy E and at frequency k, respectively. -/
def deficit (U : Set (Euc d)) (σ E : ℝ) : ℝ :=
  vol U - riesz U σ E / (weylConst σ d * E ^ ((d : ℝ) / 2 + σ))

def freq (U : Set (Euc d)) (σ k : ℝ) : ℝ :=
  vol U - riesz U σ (k ^ 2) / (weylConst σ d * k ^ ((d : ℝ) + 2 * σ))

def countGap (U : Set (Euc d)) (E : ℝ) : ℝ :=
  weylConst 0 d * vol U * E ^ ((d : ℝ) / 2) - dirichletCount U E

def timeScale (d : ℕ) (σ k : ℝ) : ℝ := ((d : ℝ) + 2 * σ) / (12 * k ^ 2)

/-- The variational cost on the real smooth core of the Dirichlet form. -/
def cost (U : Set (Euc d)) (s : ℝ) (v : Euc d → ℝ) : ℝ :=
  (∫ x in U, (1 - v x) ^ 2) + s * energy v

/-- Infimum on the form core, equivalent by density to minimization on H¹₀. -/
def loss (U : Set (Euc d)) (s : ℝ) : ℝ :=
  sInf (cost U s '' (testFunctions U : Set (Euc d → ℝ)))

def traceLoss (U : Set (Euc d)) (t : ℝ) : ℝ :=
  vol U - (4 * Real.pi * t) ^ ((d : ℝ) / 2) * heatTrace U t

/-- Spectral measure of the constant one vector, characterized by its resolvent.
The measure is on nonnegative energies. -/
def Resolves (U : Set (Euc d)) (μ : Measure ℝ) : Prop :=
  μ Set.univ = volume U ∧ μ (Set.Iio 0) = 0 ∧
  ∀ s : ℝ, 0 < s → vol U - loss U s = ∫ z, (1 + s * z)⁻¹ ∂μ

/-- Heat-content loss from the scalar spectral measure of the constant vector.
Here the spectral theorem and uniqueness of the Stieltjes transform identify the measure. -/
def contentLoss (U : Set (Euc d)) (t : ℝ) : ℝ :=
  vol U - ∫ z, Real.exp (-t * z) ∂(Classical.epsilon (Resolves U))

def countConstant (d : ℕ) : ℝ :=
  12 + 32 * Real.sqrt (2 * (d : ℝ) / (d + 2))

def shiftGap (U : Set (Euc d)) (q : Euc d) : ℝ :=
  vol ((U \ translateSet U q) ∪ (translateSet U q \ U))

def transverseGap (U : Set (Euc d)) (e : Euc d) (E : ℝ) : ℝ :=
  sSup (shiftGap U '' {q | ⟪q, e⟫ = 0 ∧ ‖q‖ ≤ (Real.sqrt E)⁻¹})

/-- The dimension-free chord integral, with x = 2√u. -/
def chord (u : ℝ) : ℝ :=
  let x := 2 * Real.sqrt u
  3 / 4 * ∫ r in (0 : ℝ)..min 2 x,
    (r * (x - r) / x) * (2 - r * (x - r) / (2 + x - 2 * r))

def betaWeight (a w : ℝ) : ℝ :=
  w ^ ((3 : ℝ) / 2) * (1 - w) ^ ((a - 3) / 2)

def multiplier (a δ : ℝ) : ℝ :=
  1 - if a = 1 then chord (δ ^ 2 / 4)
  else (∫ w in (0 : ℝ)..1, chord (δ ^ 2 / (4 * w)) * betaWeight a w) /
    (∫ w in (0 : ℝ)..1, betaWeight a w)

/-- A finite family of disjoint nonempty integer intervals, all in [lo,hi].
The last conjunct uses the size of the union. -/
def Blocks (lo hi width total : ℝ) (good : ℕ → Prop) : Prop :=
  ∃ family : Finset (Finset ℕ),
    (∀ block ∈ family, ∃ a b : ℕ, a ≤ b ∧ block = Finset.Icc a b ∧
      lo ≤ a ∧ (b : ℝ) ≤ hi ∧ width ≤ block.card ∧ ∀ j ∈ block, good j) ∧
    (∀ s ∈ family, ∀ t ∈ family, s ≠ t → Disjoint s t) ∧
    total ≤ (family.biUnion id).card

def eta (U : Set (Euc d)) (N : ℝ) : ℝ :=
  loss U (((d : ℝ) + 2) / (12 * predict U (16 * N))) / (64 * vol U)

def Gain (U : Set (Euc d)) (η : ℝ) (j : ℕ) : Prop :=
  predict U (j * (1 + η)) < dirichletEig U j ∧
  ∀ E ∈ Set.Icc (predict U j) (predict U (j * (1 + η))), ∀ σ : ℝ, 0 ≤ σ →
    0 < freq U 1 (Real.sqrt E) / 17 ∧
    freq U 1 (Real.sqrt E) / 17 ≤ freq U σ (Real.sqrt E) ∧
    riesz U σ E < discrete U σ E

end Drum
end
