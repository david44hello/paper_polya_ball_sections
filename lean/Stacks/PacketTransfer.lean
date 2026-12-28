-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PacketStep

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum
namespace Stacks.Packets

variable {d N : ℕ} {D : ℕ → Set (Euc d)} {q : ℕ → ℝ}
  {S : ∀ j, Patch.Spectrum (D j) (q j)} {θ : ℕ → ℕ → ℝ}
  {u : ℕ → ℤ → Euc d → ℝ}

/-- For a sequence of tables and frequencies, a chain of signed packets
at the integer times from −N to N. Only the restriction of each local
error to the actual table matters. -/
structure Chain (S : ∀ j, Patch.Spectrum (D j) (q j)) (θ : ℕ → ℕ → ℝ)
    (N : ℕ) (u : ℕ → ℤ → Euc d → ℝ) : Prop where
  test : ∀ k : ℤ, k.natAbs ≤ N → ∀ᶠ j in atTop, u j k ∈ testFunctions (D j)
  bound : ∃ C : ℝ, ∀ᶠ j in atTop, (∫ x in D j, u j 0 x ^ 2) ≤ C
  advance : ∀ k : ℤ, k.natAbs + 1 ≤ N → ∃ e : ℕ → Euc d → ℝ,
    (∀ᶠ j in atTop, MemLp (e j) 2 ∧
      Advances (S j) (θ j) (u j k) (u j (k+1)) (u j (k-1)) (e j)) ∧
    Tendsto (fun j => ∫ x in D j, e j x ^ 2) atTop (𝓝 0)

namespace Chain

theorem errors (H : Chain S θ N u) {k : ℤ} (hk : k.natAbs + 1 ≤ N)
    (n : ℕ) :
    ∃ e : ℕ → Euc d → ℝ,
    (∀ᶠ j in atTop, MemLp (e j) 2 ∧
      Advances (S j) (θ j) (u j k) (u j (k+1)) (u j (k-1)) (e j)) ∧
    Tendsto (fun j => atTime (S j) (θ j) (e j) (u j 0) n) atTop (𝓝 0) := by
  obtain ⟨e,he,ht⟩ := H.advance k hk
  obtain ⟨C,hC⟩ := H.bound
  refine ⟨e,he,?_⟩
  have hm := (ht.mul_const C).sqrt
  rw [zero_mul,Real.sqrt_zero] at hm
  apply squeeze_zero_norm' _ hm
  filter_upwards [he,hC,H.test 0 (by simp)] with j hj hb hv
  have hu : MemLp (u j 0) 2 := hv.1.continuous.memLp_of_hasCompactSupport hv.2.1
  rw [Real.norm_eq_abs]
  exact (estimate (S j) hj.1 hu _).trans (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left hb (integral_nonneg fun _ => sq_nonneg _)))

theorem mem (H : Chain S θ N u) (k : ℤ) (hk : k.natAbs ≤ N) :
    ∀ᶠ j in atTop, MemLp (u j k) 2 :=
  (H.test k hk).mono fun _ hj => hj.1.continuous.memLp_of_hasCompactSupport hj.2.1

theorem approximation (H : Chain S θ N u) :
    Approximation N (fun j k n => atTime (S j) (θ j) (u j k) (u j 0) n) := by
  constructor
  · intro k hk
    obtain ⟨e,he,ht⟩ := H.errors hk 0
    refine ht.congr' ?_
    filter_upwards [he,H.mem k (by omega),H.mem (k+1) (by omega),H.mem (k-1) (by omega),
      H.mem 0 (by simp)] with j hj hu hw hz hv
    exact (first _ _ hu hw hz hj.1 hv hj.2).symm
  intro k n hn
  obtain ⟨e,he,ht⟩ := H.errors (k := k) (by omega) (n+1)
  refine ht.congr' ?_
  filter_upwards [he,H.mem k (by omega),H.mem (k+1) (by omega),H.mem (k-1) (by omega),
    H.mem 0 (by simp)] with j hj hu hw hz hv
  exact (recursion _ _ hu hw hz hj.1 hv hj.2 n).symm

/-- Nonreturn at the endpoints controls the full cosine correlation.
No assumptions on the number of intermediate reflections enter. -/
theorem vanish (H : Chain S θ N u)
    (hp : Tendsto (fun j => ∫ x, u j N x * u j 0 x) atTop (𝓝 0))
    (hn : Tendsto (fun j => ∫ x, u j (-(N:ℤ)) x * u j 0 x) atTop (𝓝 0)) :
    Tendsto (fun j => atTime (S j) (θ j) (u j 0) (u j 0) N) atTop (𝓝 0) := by
  refine H.approximation.vanish (hp.congr' ?_) (hn.congr' ?_)
  · filter_upwards [H.test N (by simp),H.test 0 (by simp)] with j hv hu
    exact (start (S j) _ hv hu).symm
  filter_upwards [H.test (-(N:ℤ)) (by simp),H.test 0 (by simp)] with j hv hu
  exact (start (S j) _ hv hu).symm

end Chain
end Stacks.Packets
