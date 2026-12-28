-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.SmoothSharp

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.FreeWave Stacks.Edges Stacks.Patch.Spectrum
open scoped RealInnerProductSpace FourierTransform
namespace Stacks.Packets
variable {d : ℕ} {D : Set (Euc d)} {k : ℝ} (S : Patch.Spectrum D k)
    {v : Euc d → ℝ} {f : ℝ → ℝ} {a : ℝ}
open Band
variable {w : Euc d} {q s : ℝ}
open Stacks.Polytope Metric
variable {ω : Direction d} {g : ℝ → ℝ} {b : ℝ}

variable {U : ℕ → Set (Euc d)} {Q : ℕ → ℝ}
    (T : ∀ j, Patch.Spectrum (U j) (Q j)) {c : Euc d} {δ A : ℝ}

variable {η : ℕ → Euc d → ℝ}

variable {C : ℝ} {x : Euc d}

/-- Unit spectral windows, tested on arbitrary finite subsets to be
independent of how an eigenvalue of multiplicity is enumerated. -/
def UnitBound (x : Euc d) (C : ℝ) :=
  ∀ t : ℝ, 0 ≤ t → ∀ I : Finset ℕ, (∀ m ∈ I, root D m ∈ Icc t (t+1)) →
    ∑ m ∈ I, S.φ m x ^ 2 ≤ C*(1+t)^(d-1)

def UnitEstimate (T : ∀ j, Patch.Spectrum (U j) (Q j)) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j in atTop, ∀ᵐ x, ‖x‖ ≤ 41/8 → UnitBound (T j) x C

def shell (D : Set (Euc d)) (q : ℝ) (m : ℕ) := ⌊|root D m - q|⌋₊

theorem shell_mem {n m : ℕ} (h : shell D q m = n) :
    (n : ℝ) ≤ |root D m-q| ∧ |root D m-q| < n+1 := by
  subst n
  exact ⟨Nat.floor_le (abs_nonneg _),Nat.lt_floor_add_one _⟩

theorem UnitBound.shell_le (h : UnitBound S x C) (hc : 0 ≤ C) (hq : 1 ≤ q)
    (n : ℕ) (I : Finset ℕ) (hi : ∀ m ∈ I, shell D q m = n) :
    ∑ m ∈ I, S.φ m x ^ 2 ≤ 2*C*(2*q*(1+n))^(d-1) := by
  have hp : 0 ≤ q := zero_le_one.trans hq
  let p m := q ≤ root D m
  have hh (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ q+n) (J : Finset ℕ)
      (he : ∀ m ∈ J, root D m ∈ Icc t (t+1)) :
      ∑ m ∈ J, S.φ m x ^ 2 ≤ C*(2*q*(1+n))^(d-1) := by
    refine (h t ht J he).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) ?_ _) hc)
    nlinarith [mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg (α := ℝ) n)]
  rw [← Finset.sum_filter_add_sum_filter_not I p,mul_assoc,two_mul]
  refine add_le_add (hh (q+n) (by positivity) le_rfl _ ?_)
    (hh (max 0 (q-n-1)) (by positivity) (max_le (by positivity) (by linarith)) _ ?_)
  · intro m hm
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hm
    have hb := shell_mem (hi m h₁)
    rw [abs_of_nonneg (sub_nonneg.mpr h₂)] at hb
    exact ⟨by linarith,by linarith⟩
  intro m hm
  obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hm
  have hb := shell_mem (hi m h₁)
  rw [abs_of_neg (sub_neg.mpr (not_le.mp h₂))] at hb
  exact ⟨max_le (Real.sqrt_nonneg _) (by linarith),by linarith [le_max_right (0:ℝ) (q-n-1)]⟩

end Stacks.Packets
