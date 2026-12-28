-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.StretchHigh

@[expose] public section

noncomputable section
namespace Stacks.Stretch

open Drum MeasureTheory Filter Set Topology
open scoped ContDiff ENNReal
open Classical

variable {d : ℕ}

/-- The spectral density can be taken as the sum of squares of the normalized
Dirichlet modes up to the closed cutoff. Only the trace mass and the localized
estimates below are used. Radii are expressed in shortest-axis units. -/
structure Partition (x : Test d) where
  n : ℕ
  center : Fin n → Euc d
  scale : Fin n → ℝ
  positive : ∀ i, 0 < scale i
  ψ : Fin n → Euc d → ℝ
  smooth : ∀ i, ContDiff ℝ ∞ (ψ i)
  support : ∀ i, tsupport (ψ i) ⊆ Metric.ball (center i) (x.short * scale i)
  unity : ∀ z ∈ closure x.D, ∑ i, (ψ i z)^2 = 1
  ρ : Euc d → ℝ
  mass : (∫ z in x.D, ρ z) = count x.D x.k
  modes : ∀ i, IntegrableOn (fun z => (ψ i z)^2 * ρ z) x.D
  bulk : ∀ i, IntegrableOn (fun z => (ψ i z)^2) x.D
  wall : ∀ i, IntegrableOn (fun z => (ψ i z)^2) (frontier x.D) μH[((d-1 : ℕ) : ℝ)]

namespace Partition

variable {x : Test d} (P : Partition x)

def trace (i : Fin P.n) : ℝ := ∫ z in x.D, (P.ψ i z)^2 * P.ρ z
def bulkMass (i : Fin P.n) : ℝ := ∫ z in x.D, (P.ψ i z)^2
def wallMass (i : Fin P.n) : ℝ :=
  unitBallVol (d-1) / 2^(d-1) * ∫ z in frontier x.D, (P.ψ i z)^2 ∂μH[((d-1 : ℕ) : ℝ)]

def term (i : Fin P.n) : ℝ :=
  (P.trace i - c d * x.k^d * P.bulkMass i + c (d-1) / 4 * x.k^(d-1) * P.wallMass i) /
    (vol x.D * x.k^(d-1) / x.short)

def cost (i : Fin P.n) : ℝ := P.scale i ^ (d-1) / (vol x.D / x.short ^ d)

theorem cost_pos (i : Fin P.n) : 0 < P.cost i :=
  div_pos (pow_pos (P.positive i) _) (div_pos (vol_pos x.domain) (pow_pos x.short_pos _))

theorem sum_trace : ∑ i, P.trace i = count x.D x.k := by
  unfold trace
  rw [← integral_finsetSum _ (fun i _ => (P.modes i).integrable), ← P.mass]
  apply setIntegral_congr_fun x.domain.1.measurableSet
  intro z hz
  dsimp only
  rw [← Finset.sum_mul, P.unity z (subset_closure hz), one_mul]

theorem sum_bulk : ∑ i, P.bulkMass i = vol x.D := by
  unfold bulkMass
  rw [← integral_finsetSum _ (fun i _ => (P.bulk i).integrable)]
  have h : EqOn (fun z => ∑ i, (P.ψ i z)^2) (fun _ => 1) x.D :=
    fun z hz => P.unity z (subset_closure hz)
  rw [setIntegral_congr_fun x.domain.1.measurableSet h, setIntegral_const, smul_eq_mul, mul_one]
  rfl

theorem sum_wall : ∑ i, P.wallMass i = area x.D := by
  unfold wallMass
  rw [← Finset.mul_sum, ← integral_finsetSum _ (fun i _ => (P.wall i).integrable)]
  have h : EqOn (fun z => ∑ i, (P.ψ i z)^2) (fun _ => 1) (frontier x.D) :=
    fun z hz => P.unity z hz.1
  rw [setIntegral_congr_fun isClosed_frontier.measurableSet h, setIntegral_const,
    smul_eq_mul, mul_one]
  rfl

theorem sum_term : x.err = ∑ i, P.term i := by
  unfold term
  rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, P.sum_trace, P.sum_bulk, P.sum_wall]
  unfold Test.err Test.remainder
  ring

end Partition

variable {x : ℕ → Test d}

/-- Rough local estimates, vanishing total costs for small scales and
neighborhoods of critical values, and a local limit along sequences of
retained centers. The exceptional set may depend on both cutoffs. -/
structure PatchEstimates (P : (j : ℕ) → Partition (x j)) where
  C : ℝ
  pos : 0 < C
  rough : ∀ᶠ j in atTop, ∀ i, |(P j).term i| ≤ C * (P j).cost i
  total : ∀ᶠ j in atTop, (∑ i, (P j).cost i) ≤ C
  critical : ℝ → (j : ℕ) → Fin (P j).n → Prop
  small : ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop,
    (∑ i, if (P j).scale i < δ then (P j).cost i else 0) ≤ C * δ
  exceptional : ∀ δ ε : ℝ, 0 < δ → 0 < ε → ∃ τ : ℝ, 0 < τ ∧ ∀ᶠ j in atTop,
    (∑ i, if δ ≤ (P j).scale i ∧ critical τ j i then (P j).cost i else 0) ≤ ε
  retained : ∀ δ τ : ℝ, 0 < δ → 0 < τ →
    ∀ φ : ℕ → ℕ, StrictMono φ → ∀ i : (n : ℕ) → Fin (P (φ n)).n,
    (∀ n, δ ≤ (P (φ n)).scale (i n) ∧ ¬ critical τ (φ n) (i n)) →
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto
      (fun n => (P (φ (ψ n))).term (i (ψ n)) / (P (φ (ψ n))).cost (i (ψ n))) atTop (𝓝 0)

variable {P : (j : ℕ) → Partition (x j)} (H : PatchEstimates P)

theorem PatchEstimates.uniform {δ τ η : ℝ} (hd : 0 < δ) (ht : 0 < τ) (he : 0 < η) :
    ∀ᶠ j in atTop, ∀ i, δ ≤ (P j).scale i → ¬ H.critical τ j i →
      |(P j).term i| ≤ η * (P j).cost i := by
  by_contra hn
  obtain ⟨φ, hp, h⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
  push Not at h
  choose i hδ hτ hi using h
  obtain ⟨ψ, _, hψ⟩ := H.retained _ _ hd ht φ hp i (fun n => ⟨hδ n, hτ n⟩)
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp hψ η he).exists
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos ((P _).cost_pos _),
    div_lt_iff₀ ((P _).cost_pos _)] at hn
  exact (hi (ψ n)).not_ge hn.le

def PatchEstimates.cover (H : PatchEstimates P) : Cover x where
  n j := (P j).n
  term j := (P j).term
  total j := (P j).sum_term
  bounds := by
    intro ε he
    have hc := H.pos
    let δ := ε / 2 / H.C / H.C
    have hd : 0 < δ := by unfold δ; positivity
    obtain ⟨τ, ht, hτ⟩ := H.exceptional δ (ε/2/H.C) hd (by positivity)
    let a := fun (j : ℕ) (i : Fin (P j).n) => if (P j).scale i < δ then (P j).cost i else 0
    let b := fun (j : ℕ) (i : Fin (P j).n) =>
      if δ ≤ (P j).scale i ∧ H.critical τ j i then (P j).cost i else 0
    refine ⟨H.C, fun j i => H.C * (a j i + b j i), fun j => (P j).cost, hc, ?_, ?_⟩
    · filter_upwards [H.small δ hd, hτ, H.total] with j hj hj' hj''
      refine ⟨?_, hj''⟩
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      apply (mul_le_mul_of_nonneg_left (add_le_add hj hj') hc.le).trans
      unfold δ
      field_simp
      linarith
    · intro η hη
      filter_upwards [H.rough, H.uniform hd ht hη] with j hj hu
      intro i
      have hp := (P j).cost_pos i
      by_cases h : (P j).scale i < δ
      · simp only [a, b, h, not_le.mpr h, false_and, ite_true, ite_false, add_zero]
        exact (hj i).trans (le_add_of_nonneg_right (by positivity))
      by_cases h' : H.critical τ j i
      · simp only [a, b, h, le_of_not_gt h, h', and_self, ite_true, ite_false, zero_add]
        exact (hj i).trans (le_add_of_nonneg_right (by positivity))
      · simpa [a, b, h, h'] using hu i (le_of_not_gt h) h'

def LocalPatches (d : ℕ) : Prop :=
  ∀ (x : ℕ → Test d) (V : Domain d), Limit x V →
    Tendsto (fun j => (x j).freq) atTop atTop →
    (Tendsto (fun j => (x j).ratio 1) atTop atTop ∨ V = ball d) →
    ∃ (φ : ℕ → ℕ) (P : (j : ℕ) → Partition (x (φ j))), StrictMono φ ∧ Nonempty (PatchEstimates P)

theorem LocalPatches.traces (h : LocalPatches d) : LocalTraces d := by
  intro y V hv hk ha
  obtain ⟨φ, P, hp, ⟨a⟩⟩ := h y V hv hk ha
  exact ⟨φ, hp, ⟨a.cover⟩⟩

end Stacks.Stretch
end
