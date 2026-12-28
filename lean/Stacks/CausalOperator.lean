-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Stacks.Kernel

@[expose] public noncomputable section
namespace Stacks.Causal

/-- The test operator (D²−1)^L of the odd-dimensional argument. -/
def op : ℕ → (ℝ → ℝ) → (ℝ → ℝ)
  | 0, φ => φ
  | j+1, φ => deriv (deriv (op j φ)) - op j φ

end Stacks.Causal
