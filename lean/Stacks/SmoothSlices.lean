-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.SmoothLaw

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Metric Stacks.Packets Stacks.Patch.Spectrum
open scoped ContDiff
namespace Stacks.Short
variable {d : ℕ} {D : Set (Euc d)} {k : ℝ} (S : Patch.Spectrum D k) {x : Euc d}

/-- Unit energy intervals at a fixed semiclassical scale. Only the
nine consecutive intervals starting at energy one will be needed. -/
def SliceBound (x : Euc d) (n C : ℝ) :=
  ∀ i : ℕ, i < 9 → ∀ I : Finset ℕ, (∀ m ∈ I,
    n⁻¹^2 * dirichletEig0 D m ∈ Ico (1 + i*n⁻¹) (1 + i*n⁻¹ + n⁻¹)) →
    ∑ m ∈ I, S.φ m x ^ 2 ≤ C * n^(d-1)

theorem SliceBound.block {C n : ℝ} (h : SliceBound S x n C)
    (l : ℕ) (hl : l ≤ 9) (I : Finset ℕ) (hi : ∀ m ∈ I,
      n⁻¹^2 * dirichletEig0 D m ∈ Ico 1 (1+l*n⁻¹)) :
    ∑ m ∈ I, S.φ m x ^ 2 ≤ l * (C * n^(d-1)) := by
  induction l generalizing I with
  | zero =>
    have he : I = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun m hm => by
      simpa using hi m hm
    simp [he]
  | succ l ih =>
    let p := fun m => n⁻¹^2 * dirichletEig0 D m < 1+l*n⁻¹
    have ha := ih (by omega) (I.filter p)
      (fun m hm => ⟨(hi m (Finset.mem_filter.mp hm).1).1,(Finset.mem_filter.mp hm).2⟩)
    have hb := h l (by omega) (I.filter (fun m => ¬ p m)) (fun m hm => by
      obtain ⟨hm,he⟩ := Finset.mem_filter.mp hm
      refine ⟨le_of_not_gt he,?_⟩
      have hu := (hi m hm).2
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc] at hu
      exact hu)
    rw [Nat.cast_succ,add_mul,one_mul,← Finset.sum_filter_add_sum_filter_not I p]
    exact add_le_add ha hb

theorem SliceBound.window {C n t : ℝ} (h : SliceBound S x n C)
    (hn : 1 ≤ n) (ht : n ≤ t) (ht' : t < n+1)
    (I : Finset ℕ) (hi : ∀ m ∈ I, root D m ∈ Icc t (t+1)) :
    ∑ m ∈ I, S.φ m x ^ 2 ≤ 9 * (C * n^(d-1)) := by
  have hp : 0 < n := by linarith
  have hh := h.block S 9 (by omega) I
  norm_num only [Nat.cast_ofNat] at hh
  apply hh
  intro m hm
  obtain ⟨ha,hb⟩ := hi m hm
  have h₁ := (Real.le_sqrt hp.le (dirichletEig0_nonneg D m)).mp (ht.trans ha)
  have h₂ := (Real.sqrt_lt (dirichletEig0_nonneg D m)
    (by positivity : 0 ≤ n+2)).mp (lt_of_le_of_lt hb (by linarith))
  rw [inv_pow,inv_mul_eq_div,mem_Ico,le_div_iff₀ (by positivity : 0 < n^2),
    div_lt_iff₀ (by positivity : 0 < n^2)]
  refine ⟨by simpa using h₁,?_⟩
  rw [show (1+9*n⁻¹)*n^2 = n^2+9*n by field_simp]
  nlinarith

end Stacks.Short
