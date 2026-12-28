-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Model

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical


abbrev Mat (m : ℕ) := Matrix (Fin m) (Fin m) ℝ

/-- For a real symmetric matrix the sum of the negative parts of the eigenvalues.
The supremum formulation allows an arbitrary orthogonal change of basis. -/
def negativeTrace {m : ℕ} (C : Mat m) : ℝ :=
  sSup {r | ∃ Q : Mat m, Q.transpose * Q = 1 ∧
    r = ∑ i, max (-(Q.transpose * C * Q) i i) 0}

/-- The free-end quadratic form on smooth paths, with no endpoint constraint. -/
def freeForm {m : ℕ} (b : ℝ) (L : ℝ → Mat m) (u : ℝ → Euc m) : ℝ :=
  ∫ t in (0 : ℝ)..b, ‖deriv u t‖ ^ 2 - ∑ i, ∑ j, u t i * L t i j * u t j

/-- A finite family whose every nonzero linear combination has strictly negative form.
Smooth paths restricted to the interval are a form core for free endpoints. -/
def NegativeSpace {m : ℕ} (b : ℝ) (L : ℝ → Mat m) (n : ℕ) : Prop :=
  ∃ u : Fin n → ℝ → Euc m, (∀ i, ContDiff ℝ 1 (u i)) ∧
    ∀ a : Fin n → ℝ, a ≠ 0 → freeForm b L (∑ i, a i • u i) < 0

/-- Write F = R², where R is any positive definite real symmetric matrix. -/
def phaseBound {m : ℕ} (R : Mat m) (L : ℝ → Mat m) (t : ℝ) : ℝ :=
  Matrix.trace (R * R) - negativeTrace (R⁻¹ * (L t - (R * R) * (R * R)) * R⁻¹)

end Drum
end
