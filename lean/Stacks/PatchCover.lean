-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Stacks.Core
public import Drum.Analysis

@[expose] public noncomputable section

open Drum Set Metric
open scoped ContDiff

namespace Stacks.Patch

variable {d : ℕ} {K : Set (Euc d)} {r : Euc d → ℝ}

/-- A finite Vitali selection for a prescribed positive radius field. -/
structure Net (K : Set (Euc d)) (r : Euc d → ℝ) where
  n : ℕ
  c : Fin n → Euc d
  mem : ∀ i, c i ∈ K
  pos : ∀ i, 0 < r (c i)
  disjoint : Pairwise fun i j => Disjoint (ball (c i) (r (c i))) (ball (c j) (r (c j)))
  cover : ∀ x ∈ K, ∃ i, x ∈ ball (c i) (4 * r (c i))

theorem select (hK : IsCompact K) (hr : ∀ x ∈ K, 0 < r x) : Nonempty (Net K r) := by
  classical
  obtain ⟨t, ht, ft, cov⟩ := hK.elim_finite_subcover_image
    (b := K) (c := fun x => ball x (r x)) (fun _ _ => isOpen_ball)
    (fun x hx => mem_iUnion₂.mpr ⟨x, hx, mem_ball_self (hr x hx)⟩)
  obtain ⟨R,hR⟩ := (ft.image r).bddAbove
  obtain ⟨u,hu,dj,hc⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_ball
    t id r R (fun x hx => hR (mem_image_of_mem r hx)) 4 (by norm_num)
  let _ := (ft.subset hu).fintype
  let e := (Fintype.equivFin u).symm
  refine ⟨⟨Fintype.card u, fun i => (e i).val, fun i => ht (hu (e i).property),
    fun i => hr _ (ht (hu (e i).property)), ?_, ?_⟩⟩
  · intro i j hij
    exact dj (e i).property (e j).property fun he => hij (e.injective (Subtype.ext he))
  · intro x hx
    obtain ⟨a,ha,hx⟩ := mem_iUnion₂.mp (cov hx)
    obtain ⟨b,hb,sub⟩ := hc a ha
    refine ⟨e.symm ⟨b,hb⟩, ?_⟩
    rw [e.apply_symm_apply]
    exact sub hx

namespace Net

variable (N : Net K r)

def bump (i : Fin N.n) : ContDiffBump (N.c i) :=
  ⟨4 * r (N.c i), 9 / 2 * r (N.c i), by have := N.pos i; positivity,
    by linarith [N.pos i]⟩

def weight (x : Euc d) := ∑ i, (N.bump i x)^2

theorem component (i : Fin N.n) (x : Euc d) : (N.bump i x)^2 ≤ N.weight x :=
  Finset.single_le_sum (f := fun j => (N.bump j x)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem covered {x : Euc d} (hx : x ∈ K) : 1 ≤ N.weight x := by
  obtain ⟨i,hi⟩ := N.cover x hx
  have h := N.component i x
  rwa [(N.bump i).one_of_mem_closedBall (ball_subset_closedBall hi), one_pow] at h

/-- A fixed smooth correction, identically zero when the weight exceeds one. -/
def correction : ContDiffBump (0 : ℝ) := ⟨1/2, 1, by norm_num, by norm_num⟩

def denom (x : Euc d) := N.weight x + (correction (N.weight x))^2

theorem lower (x : Euc d) : 1/2 ≤ N.denom x := by
  have h0 : 0 ≤ N.weight x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  by_cases h : N.weight x ≤ 1 / 2
  · have hx : N.weight x ∈ closedBall (0 : ℝ) correction.rIn := by
      rw [mem_closedBall, dist_zero_right, Real.norm_of_nonneg h0]
      exact h
    rw [denom, correction.one_of_mem_closedBall hx, one_pow]
    linarith
  · exact (le_of_not_ge h).trans (le_add_of_nonneg_right (sq_nonneg _))

theorem positive (x : Euc d) : 0 < N.denom x := lt_of_lt_of_le (by norm_num) (N.lower x)

theorem denom_eq {x : Euc d} (hx : x ∈ K) : N.denom x = N.weight x := by
  have h := N.covered hx
  have hg : correction.rOut ≤ dist (N.weight x) (0 : ℝ) := by
    rw [dist_zero_right, Real.norm_of_nonneg (by linarith : 0 ≤ N.weight x)]
    exact h
  simp [denom, correction.zero_of_le_dist hg]

def ψ (i : Fin N.n) (x : Euc d) := N.bump i x / Real.sqrt (N.denom x)

theorem smooth (i : Fin N.n) : ContDiff ℝ ∞ (N.ψ i) := by
  have hw : ContDiff ℝ ∞ N.weight :=
    ContDiff.sum (fun j _ => (N.bump j).contDiff.pow 2)
  have hd : ContDiff ℝ ∞ N.denom := hw.add ((correction.contDiff.comp hw).pow 2)
  exact (N.bump i).contDiff.fun_div (hd.sqrt (fun x => (N.positive x).ne'))
    (fun x => (Real.sqrt_pos.mpr (N.positive x)).ne')

theorem support (i : Fin N.n) : tsupport (N.ψ i) ⊆ ball (N.c i) (5 * r (N.c i)) := by
  have hs : Function.support (N.ψ i) ⊆ Function.support (N.bump i) := by
    intro x hx he
    apply hx
    simp [ψ, he]
  have h : tsupport (N.ψ i) ⊆ tsupport (N.bump i) := closure_mono hs
  rw [(N.bump i).tsupport_eq] at h
  refine h.trans (closedBall_subset_ball ?_)
  change 9 / 2 * r (N.c i) < _
  linarith [N.pos i]

theorem square (i : Fin N.n) (x : Euc d) : (N.ψ i x)^2 = (N.bump i x)^2 / N.denom x := by
  rw [ψ, div_pow, Real.sq_sqrt (N.positive x).le]

theorem bound (i : Fin N.n) (x : Euc d) : (N.ψ i x)^2 ≤ 1 := by
  rw [N.square, div_le_iff₀ (N.positive x), one_mul]
  exact (N.component i x).trans (le_add_of_nonneg_right (sq_nonneg _))

theorem unity (x : Euc d) (hx : x ∈ K) : ∑ i, (N.ψ i x)^2 = 1 := by
  simp_rw [N.square, ← Finset.sum_div]
  change N.weight x / N.denom x = 1
  rw [← N.denom_eq hx, div_self (N.positive x).ne']

end Net
end Stacks.Patch
