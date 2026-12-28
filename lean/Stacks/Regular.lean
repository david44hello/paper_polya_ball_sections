-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Stacks.Kernel
public import Stacks.StationaryReduction

@[expose] public noncomputable section
open MeasureTheory Set
namespace Stacks.Ball

/-- The regularity needed at the two endpoints, stated in terms of
distributional derivatives of the input on the whole real line. -/
def Regular (m : ℕ) (f : ℝ → ℝ) : Prop :=
  (∀ n : ℕ, m = 2*n+2 →
    ∃ b, MemLp b 4 volume ∧ Even.WeakDerivative n (Even.conjugateInput f) b) ∧
  (∀ L : ℕ, m = 2*L+1 →
    ∀ j ≤ L, ∃ b, MemLp b 2 volume ∧ Even.WeakDerivative j f b)

end Stacks.Ball
