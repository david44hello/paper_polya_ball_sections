-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Orthogonal
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.Instances.Matrix

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff Matrix Pointwise
open Classical

noncomputable section

namespace Drum

/-! ## 1. Euclidean geometry, volumes, and Weyl constants -/

/-- `d`-dimensional Euclidean space `ℝ^d`. -/
abbrev Euc (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-- Volume `ω_d` of the open unit ball in `ℝ^d`. -/
def unitBallVol (d : ℕ) : ℝ :=
  (volume (Metric.ball (0 : Euc d) 1)).toReal

/-- Lebesgue measure `|U|` of a set `U ⊂ ℝ^d`, as a real number. -/
def vol {d : ℕ} (U : Set (Euc d)) : ℝ :=
  (volume U).toReal

/-- An open set `U ⊂ ℝ^d` of positive finite Lebesgue measure `0 < |U| < ∞`. -/
def IsFiniteVolOpen {d : ℕ} (U : Set (Euc d)) : Prop :=
  IsOpen U ∧ 0 < volume U ∧ volume U < ⊤

/-- A bounded open set `U ⊂ ℝ^d` of positive Lebesgue measure. -/
def IsBoundedPosOpen {d : ℕ} (U : Set (Euc d)) : Prop :=
  IsOpen U ∧ Bornology.IsBounded U ∧ 0 < volume U

/-- Volume radius `R = (|U| / ω_d)^{1/d}` of a set `U ⊂ ℝ^d`. -/
def volRadius {d : ℕ} (U : Set (Euc d)) : ℝ :=
  (vol U / unitBallVol d) ^ (1 / (d : ℝ))

/-- Open Euclidean ball `B_R` centered at `0` with the same volume as `U`. -/
def equalVolBall {d : ℕ} (U : Set (Euc d)) : Set (Euc d) :=
  Metric.ball (0 : Euc d) (volRadius U)

/-- Semiclassical constant `L_{γ,m} = Γ(1 + γ) / ((4π)^{m/2} Γ(1 + γ + m/2))`. -/
def weylConst (γ : ℝ) (m : ℕ) : ℝ :=
  Real.Gamma (1 + γ) / ((4 * Real.pi) ^ ((m : ℝ) / 2) * Real.Gamma (1 + γ + (m : ℝ) / 2))

/-- Translate `U + y = {x : x - y ∈ U}`. -/
def translateSet {d : ℕ} (U : Set (Euc d)) (y : Euc d) : Set (Euc d) :=
  {x : Euc d | x - y ∈ U}

/-- Dilation `r U = {x : r⁻¹ • x ∈ U}` for `r > 0`. -/
def dilateSet {d : ℕ} (r : ℝ) (U : Set (Euc d)) : Set (Euc d) :=
  {x : Euc d | r⁻¹ • x ∈ U}

/-! ## 2. Real Dirichlet test functions, variational eigenvalues, counts, and Riesz means -/

/-- Partial derivative `∂_i u(x)` along the `i`-th standard basis vector. -/
def pd {d : ℕ} (i : Fin d) (u : Euc d → ℝ) (x : Euc d) : ℝ :=
  fderiv ℝ u x (EuclideanSpace.single i 1)

/-- Squared Euclidean gradient norm `|∇u(x)|² = ∑_i (∂_i u(x))²`. -/
def gradSq {d : ℕ} (u : Euc d → ℝ) (x : Euc d) : ℝ :=
  ∑ i : Fin d, (pd i u x) ^ 2

/-- Squared `L²` norm `∫ |u|²`. -/
def mass {d : ℕ} (u : Euc d → ℝ) : ℝ :=
  ∫ x : Euc d, (u x) ^ 2

/-- Dirichlet energy `∫ |∇u|²`. -/
def energy {d : ℕ} (u : Euc d → ℝ) : ℝ :=
  ∫ x : Euc d, gradSq u x

/-- Real `L²` inner product `∫ u v`. -/
def l2Inner {d : ℕ} (u v : Euc d → ℝ) : ℝ :=
  ∫ x : Euc d, u x * v x

/-- `C_c^∞(U; ℝ)`: smooth real-valued functions with compact support contained in `U`. -/
def testFunctions {d : ℕ} (U : Set (Euc d)) : Submodule ℝ (Euc d → ℝ) where
  carrier := {u | ContDiff ℝ (∞ : WithTop ℕ∞) u ∧ HasCompactSupport u ∧ tsupport u ⊆ U}
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero,
    Eq.substr (p := fun s => s ⊆ U) (tsupport_zero (X := Euc d) (α := ℝ)) (Set.empty_subset U)⟩
  add_mem' := fun ⟨hu1, hu2, hu3⟩ ⟨hv1, hv2, hv3⟩ =>
    ⟨hu1.add hv1, hu2.add hv2, (tsupport_add _ _).trans (Set.union_subset hu3 hv3)⟩
  smul_mem' := fun c _ ⟨hu1, hu2, hu3⟩ =>
    ⟨contDiff_const.smul hu1, hu2.smul_left (f := fun _ => c),
      (tsupport_smul_subset_right (fun _ => c) _).trans hu3⟩

/-- The `(k + 1)`-st Dirichlet eigenvalue `λ_{k+1}(U)` (0-indexed by `k : ℕ`) of `-Δ` on `U ⊂ ℝ^d`,
defined via the Courant–Fischer min-max principle on the real form core `C_c^∞(U)`. -/
def dirichletEig0 {d : ℕ} (U : Set (Euc d)) (k : ℕ) : ℝ :=
  sInf {m : ℝ | ∃ V : Submodule ℝ (Euc d → ℝ),
    V ≤ testFunctions U ∧ Module.finrank ℝ V = k + 1 ∧ ∀ u ∈ V, energy u ≤ m * mass u}

/-- The `n`-th Dirichlet eigenvalue `λ_n(U)` (`n ≥ 1`), ordered nondecreasingly with multiplicity. -/
def dirichletEig {d : ℕ} (U : Set (Euc d)) (n : ℕ) : ℝ :=
  dirichletEig0 U (n - 1)

open Classical in
/-- Closed Dirichlet eigenvalue counting function `N_U(E) = #{n ≥ 1 : λ_n(U) ≤ E}`.
Empty sets have zero count. -/
def dirichletCount {d : ℕ} (U : Set (Euc d)) (E : ℝ) : ℕ :=
  if U = ∅ then 0 else Set.ncard {k : ℕ | dirichletEig0 U k ≤ E}

open Classical in
/-- Riesz mean `R_γ(U, z) = ∑_k (z - λ_{k+1}(U))_+^γ` for `γ > 0`. Empty sets contribute `0`. -/
def rieszMean {d : ℕ} (γ : ℝ) (U : Set (Euc d)) (z : ℝ) : ℝ :=
  if U = ∅ then 0 else ∑' k : ℕ, (max (z - dirichletEig0 U k) 0) ^ γ

open Classical in
/-- Dirichlet heat trace `Tr e^{-t A_U} = ∑_k e^{-t λ_{k+1}(U)}`. Empty sets contribute `0`. -/
def heatTrace {d : ℕ} (U : Set (Euc d)) (t : ℝ) : ℝ :=
  if U = ∅ then 0 else ∑' k : ℕ, Real.exp (-t * dirichletEig0 U k)

end Drum
end
