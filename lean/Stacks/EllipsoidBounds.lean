-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core

@[expose] public section

noncomputable section

namespace Stacks.Ellipsoid

open Drum MeasureTheory

variable {d : ℕ}

/-- Right side of the counting inequality in Theorem 1.1. -/
def weylTerm (U : Set (Euc d)) (E : ℝ) : ℝ :=
  unitBallVol d / (2 * Real.pi) ^ d * vol U * E ^ ((d : ℝ) / 2)

/-- The strict counting inequality in terms of the companion's closed count. -/
def StrictCount (U : Set (Euc d)) : Prop :=
  ∀ E : ℝ, 0 < E → (dirichletCount U E : ℝ) < weylTerm U E

/-- Bound the cardinality of the closed sublevel set by testing every finite
subset. This formulation also rules out an infinite sublevel set, for which
`Set.ncard` alone would return zero. -/
def ClosedCountBound (U : Set (Euc d)) : Prop :=
  ∀ E : ℝ, 0 < E → ∀ s : Set ℕ, s.Finite → s ⊆ {j | dirichletEig0 U j ≤ E} →
    (s.ncard : ℝ) < weylTerm U E

variable {U : Set (Euc d)}

theorem closedCountBound_iff (hne : U ≠ ∅) :
    ClosedCountBound U ↔
      (∀ E : ℝ, 0 < E → {j | dirichletEig0 U j ≤ E}.Finite) ∧ StrictCount U := by
  classical
  constructor
  · intro h
    have hf (E : ℝ) (hE : 0 < E) : {j | dirichletEig0 U j ≤ E}.Finite := by
      by_contra hinf
      obtain ⟨n, hn⟩ := exists_nat_gt (weylTerm U E)
      obtain ⟨s, hs, hfin, hcard⟩ := Set.Infinite.exists_subset_ncard_eq hinf n
      exact hn.not_ge (hcard ▸ (h E hE s hfin hs).le)
    refine ⟨hf, fun E hE => ?_⟩
    rw [dirichletCount, ite_eq_right hne]
    exact h E hE _ (hf E hE) Set.Subset.rfl
  · rintro ⟨hf, hc⟩ E hE s _ hs
    have h := hc E hE
    rw [dirichletCount, ite_eq_right hne] at h
    exact lt_of_le_of_lt (Nat.cast_le.mpr (Set.ncard_le_ncard hs (hf E hE))) h

/-- The set whose infimum defines the zero-indexed variational eigenvalue. -/
def trialLevels (U : Set (Euc d)) (k : ℕ) : Set ℝ :=
  {m | ∃ V : Submodule ℝ (Euc d → ℝ), V ≤ testFunctions U ∧ Module.finrank ℝ V = k + 1 ∧
    ∀ u ∈ V, energy u ≤ m * mass u}

/-- Restrict a test space to a smaller dimension. -/
theorem trialLevels_antitone (U : Set (Euc d)) : Antitone (trialLevels U) := by
  intro i j hij m hm
  obtain ⟨V, hV, hdim, htest⟩ := hm
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank
    (show i + 1 ≤ Module.finrank ℝ V by omega)
  let W := Submodule.span ℝ (Set.range (V.subtype ∘ f))
  have hWV : W ≤ V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    exact (f k).property
  refine ⟨W, hWV.trans hV, ?_, fun u hu => htest u (hWV hu)⟩
  exact (finrank_span_eq_card (hf.map' V.subtype V.ker_subtype)).trans (Fintype.card_fin _)

/-- Below a positive threshold with finite count, the variational indices form
an initial segment. Finiteness excludes empty trial sets in high dimensions,
since the infimum of the empty set in the reals is zero. -/
theorem earlier_index_le {E : ℝ} (hE : 0 < E)
    (hf : {j | dirichletEig0 U j ≤ E}.Finite) {i j : ℕ} (hij : i ≤ j)
    (hj : dirichletEig0 U j ≤ E) : dirichletEig0 U i ≤ E := by
  obtain ⟨b, hb⟩ := hf.bddAbove
  let m := max j (b + 1)
  have hm : (trialLevels U m).Nonempty := by
    by_contra h
    have he : dirichletEig0 U m ≤ E := by
      change sInf (trialLevels U m) ≤ E
      rw [Set.not_nonempty_iff_eq_empty.mp h, Real.sInf_empty]
      exact hE.le
    have : m ≤ b := hb (show m ∈ {k | dirichletEig0 U k ≤ E} from he)
    omega
  have hj' := hm.mono (trialLevels_antitone U (le_max_left j (b + 1)))
  change sInf (trialLevels U i) ≤ E
  by_cases h : BddBelow (trialLevels U i)
  · exact (csInf_le_csInf h hj' (trialLevels_antitone U hij)).trans hj
  · rw [Real.sInf_of_not_bddBelow h]
    exact hE.le

/-- The energy for which the Weyl term is exactly `k`. -/
def weylEnergy (U : Set (Euc d)) (k : ℕ) : ℝ :=
  4 * Real.pi ^ 2 * ((k : ℝ) / (unitBallVol d * vol U)) ^ (2 / (d : ℝ))

theorem weylEnergy_spec (hd : 0 < d) (hv : IsFiniteVolOpen U) {k : ℕ} (hk : 1 ≤ k) :
    0 < weylEnergy U k ∧ weylTerm U (weylEnergy U k) = k := by
  have hω : 0 < unitBallVol d := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume (0 : Euc d) zero_lt_one).ne' measure_ball_lt_top.ne
  have hvol : 0 < vol U := ENNReal.toReal_pos hv.2.1.ne' hv.2.2.ne
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hπ : 0 < 2 * Real.pi := by positivity
  have hq : 0 < (k : ℝ) / (unitBallVol d * vol U) := by positivity
  unfold weylTerm weylEnergy
  refine ⟨by positivity, ?_⟩
  rw [show 4 * Real.pi ^ 2 = (2 * Real.pi) ^ 2 by ring,
    Real.mul_rpow (sq_nonneg _) (Real.rpow_nonneg hq.le _),
    ← Real.rpow_natCast_mul hπ.le, ← Real.rpow_mul hq.le,
    show (2 : ℕ) * ((d : ℝ) / 2) = (d : ℝ) by
      push_cast
      ring,
    show (2 / (d : ℝ)) * ((d : ℝ) / 2) = 1 by field_simp,
    Real.rpow_one, Real.rpow_natCast]
  field_simp

/-- The one-indexed eigenvalue formulation in Theorem 1.1. -/
def StrictEigenvalues (U : Set (Euc d)) : Prop :=
  ∀ k : ℕ, 1 ≤ k → weylEnergy U k < dirichletEig U k

/-- Invert the counting theorem at the exact Weyl threshold. Both conclusions
use the same cardinality bound, with no separate spectral assumptions. -/
theorem ClosedCountBound.conclusions (h : ClosedCountBound U) (hd : 0 < d)
    (hv : IsFiniteVolOpen U) : StrictCount U ∧ StrictEigenvalues U := by
  have hne : U ≠ ∅ := by
    intro hu
    exact hv.2.1.ne' (by rw [hu, measure_empty])
  obtain ⟨hf, hc⟩ := (closedCountBound_iff hne).mp h
  refine ⟨hc, fun k hk => ?_⟩
  obtain ⟨he, hterm⟩ := weylEnergy_spec hd hv hk
  by_contra! hle
  have hs : (Finset.range k : Set ℕ) ⊆ {i | dirichletEig0 U i ≤ weylEnergy U k} := by
    intro i hi
    have hik : i < k := Finset.mem_range.mp hi
    exact earlier_index_le he (hf _ he) (show i ≤ k - 1 by omega) hle
  have hlt := h _ he _ (Finset.finite_toSet _) hs
  rw [Set.ncard_coe_finset, Finset.card_range, hterm] at hlt
  exact lt_irrefl _ hlt

end Stacks.Ellipsoid
end
