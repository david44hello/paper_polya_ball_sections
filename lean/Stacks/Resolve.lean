-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Stacks.PatchTrace
public import Drum.Analysis
public import Stacks.ResolveScalar
public import Stacks.ResolveVariation

@[expose] public noncomputable section

open Drum MeasureTheory Set Filter Topology

namespace Stacks.Resolve

variable {d : ℕ} {U : Set (Euc d)}

/-- Compare with the smooth contraction and absorb the error of near minimization. -/
theorem Near.l1_bound {t δ : ℝ} {f u : testFunctions U}
    (h : Near t δ f u) (hU : IsFiniteVolOpen U) (ht : 0 < t) (hδ : 0 < δ) :
    (∫ x, |u.val x|) ≤ (∫ x, |f.val x|) + δ * (1 + 3 * volume.real U) := by
  obtain ⟨w, he, hm⟩ := competitor hU hδ u f
  have hw := h w
  unfold objective at hw
  have hc : 0 ≤ δ^2 * (1 + 3 * volume.real U) := by positivity
  apply le_of_mul_le_mul_left _ hδ
  linarith only [hm, hw, mul_le_mul_of_nonneg_left he ht.le, hc]

/-- At any requested tolerance up to one, a single smooth test gives all
three estimates simultaneously, with the same error for every mode. -/
theorem approximate {k : ℝ} (S : Stacks.Patch.Spectrum U k) (f : testFunctions U)
    {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ u : testFunctions U, t * energy u.val ≤ mass f.val + ε ∧
      (∫ x, |u.val x|) ≤ (∫ x, |f.val x|) + ε ∧
      ∀ j, |l2Inner (S.φ j) u.val - l2Inner (S.φ j) f.val / (1+t*dirichletEig0 U j)| ≤ ε := by
  let C := 1 + 3 * volume.real U
  have hC : 1 ≤ C := le_add_of_nonneg_right (by positivity)
  have hp : 0 < C := zero_lt_one.trans_le hC
  let δ := ε / C
  have hδ : 0 < δ := div_pos hε hp
  have hδε : δ ≤ ε := div_le_self hε.le hC
  obtain ⟨u, hu⟩ := exists_near ht hδ f
  refine ⟨u, hu.energy_bound.trans ?_, ?_, fun j => (hu.coefficient S ht hδ j).trans hδε⟩
  · have hsq : δ^2 ≤ δ := by
      rw [sq]
      exact mul_le_of_le_one_right hδ.le (hδε.trans hε')
    exact add_le_add_right (hsq.trans hδε) _
  · have he : δ * C = ε := div_mul_cancel₀ ε hp.ne'
    exact (hu.l1_bound S.domain ht hδ).trans_eq (congrArg ((∫ x, |f.val x|) + ·) he)

/-- Smooth approximation to one Dirichlet resolvent step. -/
theorem step {d : ℕ} {U : Set (Euc d)} {k : ℝ} (S : Stacks.Patch.Spectrum U k)
    {f : Euc d → ℝ} (hf : f ∈ testFunctions U) {t : ℝ} (ht : 0 < t) :
    ∃ u : ℕ → Euc d → ℝ, (∀ n, u n ∈ testFunctions U) ∧
    (∀ n, t * energy (u n) ≤ mass f + 1 / ((n:ℝ)+1)) ∧
    (∀ n, (∫ x, |u n x|) ≤ (∫ x, |f x|) + 1 / ((n:ℝ)+1)) ∧
    ∀ j, Tendsto (fun n => l2Inner (S.φ j) (u n)) atTop
      (𝓝 (l2Inner (S.φ j) f / (1+t*dirichletEig0 U j))) := by
  have hp (n : ℕ) : 0 < 1 / ((n:ℝ)+1) := by positivity
  have hb (n : ℕ) : 1 / ((n:ℝ)+1) ≤ 1 :=
    div_le_self zero_le_one (le_add_of_nonneg_left (by positivity))
  choose u he hl hc using fun n => approximate S ⟨f,hf⟩ ht (hp n) (hb n)
  refine ⟨fun n => (u n).val, fun n => (u n).property, he, hl, fun j => ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ => dist_nonneg)
    (fun n => by rw [Real.dist_eq]; exact hc n j) tendsto_one_div_add_atTop_nhds_zero_nat

end Stacks.Resolve
