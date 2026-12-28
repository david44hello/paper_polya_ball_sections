-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Drum.Analysis

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

namespace Stacks.Packets

/-- Mixed correlations for neighboring packets at integer multiples of
one short time. Error estimates are needed only inside a finite triangle.
Indices are signed so both branches can propagate in a single recurrence. -/
structure Approximation (N : ℕ) (C : ℕ → ℤ → ℕ → ℝ) : Prop where
  one : ∀ k : ℤ, k.natAbs + 1 ≤ N →
    Tendsto (fun j => 2*C j k 1 - (C j (k+1) 0 + C j (k-1) 0)) atTop (𝓝 0)
  step : ∀ k : ℤ, ∀ n : ℕ, k.natAbs + (n+2) ≤ N →
    Tendsto (fun j => C j k (n+2) + C j k n - (C j (k+1) (n+1) + C j (k-1) (n+1)))
      atTop (𝓝 0)

variable {N : ℕ} {C : ℕ → ℤ → ℕ → ℝ}

theorem Approximation.branches (h : Approximation N C) (k : ℤ) (n : ℕ)
    (hk : k.natAbs + n ≤ N) :
    Tendsto (fun j => 2*C j k n - (C j (k+n) 0 + C j (k-n) 0)) atTop (𝓝 0) := by
  induction n using Nat.strong_induction_on generalizing k with
  | ind n ih =>
    match n with
    | 0 =>
      simpa only [Nat.cast_zero,add_zero,sub_zero,two_mul,sub_self] using
        (tendsto_const_nhds (x := (0:ℝ)) (f := atTop (α := ℕ)))
    | 1 => simpa using h.one k hk
    | n+2 =>
      have h₁ := ih (n+1) (by omega) (k+1) (by omega)
      have h₂ := ih (n+1) (by omega) (k-1) (by omega)
      have h₀ := ih n (by omega) k (by omega)
      have he := (((h.step k n hk).const_mul 2).add h₁).add h₂ |>.sub h₀
      simp only [mul_zero,add_zero,sub_zero] at he
      apply he.congr'
      refine .of_forall fun j => ?_
      dsimp only
      rw [show k+1+↑(n+1 : ℕ) = k+↑(n+2 : ℕ) by omega,
        show k+1-↑(n+1 : ℕ) = k-n by omega,
        show k-1+↑(n+1 : ℕ) = k+n by omega,
        show k-1-↑(n+1 : ℕ) = k-↑(n+2 : ℕ) by omega]
      ring

theorem Approximation.vanish (h : Approximation N C)
    (hp : Tendsto (fun j => C j N 0) atTop (𝓝 0))
    (hm : Tendsto (fun j => C j (-(N:ℤ)) 0) atTop (𝓝 0)) :
    Tendsto (fun j => C j 0 N) atTop (𝓝 0) := by
  have ht := h.branches 0 N (by simp)
  simp only [zero_add,zero_sub] at ht
  have he := (ht.add (hp.add hm)).div_const 2
  rw [zero_add,zero_add,zero_div] at he
  exact he.congr' (.of_forall fun j => by dsimp only;ring)

end Stacks.Packets
