-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.StretchEllipse

@[expose] public section

noncomputable section
namespace Stacks.Stretch

open Drum MeasureTheory Filter Set Topology
open scoped ContDiff ENNReal
open Classical

variable {d m : ℕ}

/-- The second and third assertions of A1.4. -/
def FixedConvex (d : ℕ) : Prop :=
  ∀ V : Domain d, Smooth V → Convex ℝ V → StrictFixed V

def UniformConvex (d : ℕ) : Prop :=
  ∀ C : Family d, CompactFamily C → ConvexFamily C → Main C 1

theorem UniformConvex.fixed (h : UniformConvex d) : FixedConvex d := by
  intro V hv hc
  exact (h _ hv.singleton (by simp [ConvexFamily, hc])).strict rfl

def shrink (a : Euc m) (r : ℝ) (U : Domain m) : Domain m :=
  (fun x => a + r • (x - a)) '' U

def tube (e : (Euc (d-1) × ℝ) ≃L[ℝ] Euc d) (U : Domain (d-1)) (r : ℝ) : Domain d :=
  e '' (U ×ˢ Ioo (-r) r)

/-- Remaining geometric and spectral inputs for the converse. The separated
Dirichlet product comparison is only required for a finite set of modes. -/
structure Products (d : ℕ) where
  e : (Euc (d-1) × ℝ) ≃L[ℝ] Euc d
  A : ℝ → Map d
  axes : ∀ L : ℝ, 1 ≤ L → axis (A L) 1 / axis (A L) d = L
  volume : ∀ (L : ℝ), 1 ≤ L → ∀ V, Smooth V → vol (A L '' V) = L * vol V
  size : ∀ U, IsBoundedPosOpen U → vol (tube e U 1) = 2 * vol U ∧
    Bornology.IsBounded (tube e U 1)
  smooth : ∀ U, IsBoundedPosOpen U → Convex ℝ U → ∀ a ∈ U, ∀ r ∈ Ioo (0 : ℝ) 1,
    ∃ V, Smooth V ∧ Convex ℝ V ∧ tube e (shrink a r U) r ⊆ V ∧ V ⊆ tube e U 1
  modes : ∀ U, IsBoundedPosOpen U → Convex ℝ U → ∀ a ∈ U, ∀ r ∈ Ioo (0 : ℝ) 1,
    ∀ V, Smooth V → tube e (shrink a r U) r ⊆ V →
    ∀ L : ℝ, 1 ≤ L → ∀ k : ℝ, 0 < k → ∀ S : Finset ℕ,
      (∑ i ∈ S, (⌊L * (2*r*c 1 * √(k^2 - dirichletEig0 U i / r^2))⌋₊ : ℝ)) ≤
        count (A L '' V) k

theorem floor_sum_lower (S : Finset ℕ) (a : ℕ → ℝ) (L : ℝ) :
    L * (∑ i ∈ S, a i) - S.card ≤ ∑ i ∈ S, (⌊L * a i⌋₊ : ℝ) := by
  rw [sub_le_iff_le_add, Finset.mul_sum]
  have h := Finset.sum_le_sum (s := S) fun i _ => (Nat.lt_floor_add_one (L * a i)).le
  simpa [Finset.sum_add_distrib] using h

theorem FixedConvex.inner (hd : 2 ≤ d) (h : FixedConvex d) (P : Products d)
    {U : Domain (d-1)} (hu : IsBoundedPosOpen U) (hc : Convex ℝ U)
    {a : Euc (d-1)} (ha : a ∈ U) {k : ℝ} (hk : 0 < k)
    (S : Finset ℕ) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    (∑ i ∈ S, 2*r*c 1 * √(k^2 - dirichletEig0 U i / r^2)) ≤ 2 * phase d U k := by
  obtain ⟨V, hv, hcv, hi, ho⟩ := P.smooth U hu hc a ha r hr
  obtain ⟨K, hK⟩ := h _ hv hcv
  have hvol : vol V ≤ 2 * vol U := by
    rw [← (P.size U hu).1]
    exact ENNReal.toReal_mono (P.size U hu).2.measure_lt_top.ne (measure_mono ho)
  let b := fun i => 2*r*c 1 * √(k^2 - dirichletEig0 U i / r^2)
  by_contra! hn
  have hp : 0 < (∑ i ∈ S, b i) - 2 * phase d U k := sub_pos.mpr hn
  obtain ⟨L, hl, hl', hl''⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    ((eventually_ge_atTop K).and
      (eventually_gt_atTop ((S.card : ℝ) / ((∑ i ∈ S, b i) - 2 * phase d U k))))).exists
  have hL : 0 < L := zero_lt_one.trans_le hl
  let x : Test d := ⟨hd, V, hv.1, P.A L, k, hk⟩
  have ht := hK x rfl (by change K ≤ axis (P.A L) 1 / axis (P.A L) d; rwa [P.axes L hl])
  change count (P.A L '' V) k < c d * vol (P.A L '' V) * k ^ d at ht
  rw [P.volume L hl V hv] at ht
  have hupp : count (P.A L '' V) k < L * (2 * phase d U k) := by
    apply ht.trans_le
    calc
      _ ≤ c d * (L * (2 * vol U)) * k ^ d := by have := c_pos d; gcongr
      _ = _ := by unfold phase; ring
  have hlo := (floor_sum_lower S b L).trans (P.modes U hu hc a ha r hr V hv hi L hl k hk S)
  linarith [(div_lt_iff₀ hp).mp hl'']

/-- Approximate from inside, then take the limit for a fixed finite sum. No
continuity theorem for the full Riesz mean is needed in this direction. -/
theorem FixedConvex.half (hd : 2 ≤ d) (h : FixedConvex d) (P : Products d)
    (dis : Discrete (d-1)) : HalfOrder d := by
  intro U hu hc k hk
  obtain ⟨a, ha⟩ := nonempty_of_measure_ne_zero hu.2.2.ne'
  let S := (dis U hu (k^2)).toFinset
  let f := fun r : ℝ => ∑ i ∈ S, 2*r*c 1 * √(k^2 - dirichletEig0 U i / r^2)
  have ht : ContinuousAt f 1 := by
    unfold f
    fun_prop (disch := norm_num)
  have hm : f 1 ≤ 2 * phase d U k := by
    apply le_of_tendsto (ht.continuousWithinAt (s := Iio 1))
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with r hr
    exact h.inner hd P hu hc ha hk S hr
  have he : f 1 = 2 * sectionSum 1 U k := by
    rw [finite_sum hu S (fun i hi => le_of_not_gt fun ht' =>
      hi (Finite.mem_toFinset _ |>.mpr ht'.le))]
    simp only [f, one_mul, one_pow, div_one, Finset.mul_sum, mul_assoc]
  rw [he] at hm
  have hh := le_of_mul_le_mul_left hm (by norm_num : (0:ℝ) < 2)
  simpa only [sectionSum, Nat.cast_one, phase] using hh

end Stacks.Stretch
end
