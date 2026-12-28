-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.PolytopeSlab
public import Stacks.Separation

@[expose] public section

noncomputable section
namespace Stacks.Infimum

open Drum MeasureTheory Filter Set Topology
open scoped ENNReal ContDiff
open Classical

/-!
## Lower Dirichlet bracketing on disjoint open sets

Approximate each closed count by a finite trial space at a common
larger energy. Add the spaces, then let the excess energy tend to
zero. This preserves the multiplicity at the cutoff.
-/

variable {d : ℕ} {U V D : Set (Euc d)} {E : ℝ} {n m : ℕ}

def Trial (U : Set (Euc d)) (E : ℝ) (n : ℕ) : Prop :=
  ∃ W : Submodule ℝ (Euc d → ℝ), Module.Finite ℝ W ∧ W ≤ testFunctions U ∧
    Module.finrank ℝ W = n ∧ ∀ u ∈ W, energy u ≤ E * mass u

theorem trial_zero (U : Set (Euc d)) (E : ℝ) : Trial U E 0 := by
  refine ⟨⊥, inferInstance, bot_le, by simp, ?_⟩
  simp [energy, mass, gradSq, pd]

theorem trial_of_count (hd : 1 ≤ d) (hu : IsOpen U) (hb : Bornology.IsBounded U)
    {t : ℝ} (ht : E < t) : Trial U t (dirichletCount U E) := by
  cases he : dirichletCount U E with
  | zero => exact trial_zero U t
  | succ j =>
    have hn : U.Nonempty := by
      by_contra! h
      simp [h, dirichletCount] at he
    have hh : IsFiniteVolOpen U := ⟨hu, hu.measure_pos _ hn, hb.measure_lt_top⟩
    have hj : dirichletEig0 U j < t := lt_of_le_of_lt
      ((le_dirichletCount_iff_eig_le hd hh (Nat.succ_pos j)).mp he.ge) ht
    obtain ⟨a, ⟨W, hw, hw', h⟩, ha⟩ :=
      exists_lt_of_csInf_lt (eigSet_nonempty hd hu hn j) hj
    refine ⟨W, Module.finite_of_finrank_pos (by omega : 0 < Module.finrank ℝ W), hw, hw', ?_⟩
    exact fun u h' => (h u h').trans (mul_le_mul_of_nonneg_right ha.le
      (integral_nonneg fun _ => sq_nonneg _))

theorem count_of_trials (hd : 1 ≤ d) (hu : IsFiniteVolOpen U)
    (h : ∀ t, E < t → Trial U t n) : n ≤ dirichletCount U E := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ j =>
    apply (le_dirichletCount_iff_eig_le hd hu (Nat.succ_pos j)).mpr
    apply le_of_forall_gt
    intro t ht
    obtain ⟨s, hs, hs'⟩ := exists_between ht
    obtain ⟨W, _, hw, hr, hh⟩ := h s hs
    exact (Drum.UpperTrial.coreBound W hw hr hh).trans_lt hs'

theorem away {u : Euc d → ℝ} (hu : u ∈ testFunctions U) {x : Euc d} (hx : x ∉ U) :
    u x = 0 ∧ fderiv ℝ u x = 0 := by
  have h : x ∉ tsupport u := fun he => hx (hu.2.2 he)
  have hh : x ∉ tsupport (fderiv ℝ u) := fun he => h (tsupport_fderiv_subset ℝ he)
  exact ⟨(notMem_tsupport_iff_eventuallyEq.mp h).eq_of_nhds,
    (notMem_tsupport_iff_eventuallyEq.mp hh).eq_of_nhds⟩

theorem rayleigh_add {u v : Euc d → ℝ} (hu : u ∈ testFunctions U) (hv : v ∈ testFunctions V)
    (hd : Disjoint U V) (h : energy u ≤ E * mass u) (h' : energy v ≤ E * mass v) :
    energy (u + v) ≤ E * mass (u + v) := by
  have hf (x) : gradSq (u+v) x = gradSq u x + gradSq v x ∧
      ((u+v) x)^2 = (u x)^2 + (v x)^2 := by
    have he := fderiv_add (hu.1.differentiable (by simp) x) (hv.1.differentiable (by simp) x)
    by_cases hx : x ∈ U
    · obtain ⟨hz, he'⟩ := away hv (disjoint_left.mp hd hx)
      simp [gradSq, pd, he, he', hz]
    · obtain ⟨hz, he'⟩ := away hu hx
      simp [gradSq, pd, he, he', hz]
  unfold energy mass
  simp_rw [fun x => (hf x).1, fun x => (hf x).2]
  rw [integral_add (Polytope.gradSq_integrable hu) (Polytope.gradSq_integrable hv),
    integral_add (Polytope.square_integrable hu.1.continuous hu.2.1)
      (Polytope.square_integrable hv.1.continuous hv.2.1), mul_add]
  exact add_le_add h h'

theorem trial_add (hd : Disjoint U V) (hu : U ⊆ D) (hv : V ⊆ D)
    (a : Trial U E n) (b : Trial V E m) : Trial D E (n+m) := by
  obtain ⟨P, hP, hp, ep, h⟩ := a
  obtain ⟨Q, hQ, hq, eq, h'⟩ := b
  have htf {X : Set (Euc d)} (hs : X ⊆ D) : testFunctions X ≤ testFunctions D :=
    fun _ hf => ⟨hf.1, hf.2.1, hf.2.2.trans hs⟩
  have hz : P ⊓ Q = ⊥ := by
    apply eq_bot_iff.mpr
    intro u hmem
    change u = 0
    ext x
    by_cases hx : x ∈ U
    · exact (away (hq hmem.2) (disjoint_left.mp hd hx)).1
    · exact (away (hp hmem.1) hx).1
  refine ⟨P ⊔ Q, inferInstance, sup_le (hp.trans (htf hu)) (hq.trans (htf hv)), ?_, ?_⟩
  · have ht := Submodule.finrank_sup_add_finrank_inf_eq P Q
    rw [hz, finrank_bot, add_zero, ep, eq] at ht
    exact ht
  intro w hw
  obtain ⟨u, hu', v, hv', rfl⟩ := Submodule.mem_sup.mp hw
  exact rayleigh_add (hp hu') (hq hv') hd (h _ hu') (h' _ hv')

/-- Lower Dirichlet bracketing, retaining multiplicities at equality. -/
theorem count_add (hd : 1 ≤ d) (ho : IsOpen U) (ho' : IsOpen V)
    (hD : IsBoundedPosOpen D) (h : Disjoint U V) (hu : U ⊆ D) (hv : V ⊆ D) (E : ℝ) :
    dirichletCount U E + dirichletCount V E ≤ dirichletCount D E :=
  count_of_trials hd hD.isFiniteVolOpen fun _ ht =>
    trial_add h hu hv (trial_of_count hd ho (hD.2.1.subset hu) ht)
      (trial_of_count hd ho' (hD.2.1.subset hv) ht)

end Stacks.Infimum
end
