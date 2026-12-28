-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.StretchContact

@[expose] public section

noncomputable section
namespace Stacks.Stretch

open Drum MeasureTheory Filter Set Topology
open scoped ContDiff ENNReal
open Classical

variable {m d : ℕ} {U : Domain m} {k : ℝ}

theorem HalfOrder.bound (h : HalfOrder d) (hd : m = d - 1)
    (hu : IsBoundedPosOpen U) (hc : Convex ℝ U) : Bound d U := by
  subst m
  intro r hr
  simpa only [sectionSum, Nat.cast_one, phase] using h _ hu hc r hr

theorem Contact.active (h : Contact d U k) (hu : IsBoundedPosOpen U) (hk : 0 < k) :
    ∃ i, dirichletEig0 U i < k^2 := by
  by_contra! he
  have hp := phase_pos (d := d) hu hk
  rw [← show sectionSum 1 U k = _ from h, finite_sum hu ∅ (fun i _ => he i)] at hp
  simp at hp

/-- Convergence to the interior of a positive-measure supporting face. The
finite cutoff is common. No contact, spectral gap at k, or stabilization
of the active set is assumed. -/
structure FaceLimit (W : ℕ → Domain m) (U : Domain m) (k : ℝ) : Prop where
  domain : IsBoundedPosOpen U
  convex : Convex ℝ U
  volumes : Tendsto (fun j => vol (W j)) atTop (𝓝 (vol U))
  eigen : ∀ i, Tendsto (fun j => dirichletEig0 (W j) i) atTop (𝓝 (dirichletEig0 U i))
  cutoff : ∃ S : Finset ℕ, ∀ i ∉ S, k^2 ≤ dirichletEig0 U i ∧
    ∀ j, k^2 ≤ dirichletEig0 (W j) i
  first : ∀ i, dirichletEig0 U 0 ≤ dirichletEig0 U i
  enlarged : ∀ᶠ j in atTop, vol U ≤ vol (W j) ∧
    (∀ i, dirichletEig0 (W j) i ≤ dirichletEig0 U i) ∧
    dirichletEig0 (W j) 0 < dirichletEig0 U 0

theorem FaceLimit.no_contacts {W : ℕ → Domain m} (h : FaceLimit W U k)
    (hu : ∀ j, IsBoundedPosOpen (W j)) (dis : Discrete m) (hk : 0 < k)
    (hb : Bound d U) (hw : ∀ j, Bound d (W j)) :
    ¬ ∀ j, Contact d (W j) k := by
  intro hc
  obtain ⟨S, hs⟩ := h.cutoff
  have hl : Tendsto (fun j => c 1 * ∑ i ∈ S, √(k^2 - dirichletEig0 (W j) i)) atTop
      (𝓝 (c 1 * ∑ i ∈ S, √(k^2 - dirichletEig0 U i))) :=
    (tendsto_finsetSum S fun i _ => (tendsto_const_nhds.sub (h.eigen i)).sqrt).const_mul _
  have ht : Contact d U k := by
    unfold Contact phase
    rw [finite_sum h.domain S (fun i hi => (hs i hi).1)]
    apply tendsto_nhds_unique hl
    refine ((h.volumes.const_mul (c d)).mul_const (k^d)).congr' (Eventually.of_forall fun j => ?_)
    dsimp only
    rw [← finite_sum (hu j) S (fun i hi => (hs i hi).2 j)]
    exact (hc j).symm
  obtain ⟨i, hi⟩ := ht.active h.domain hk
  have hzero := (h.first i).trans_lt hi
  let T := S.filter (fun i => dirichletEig0 U i < k^2)
  have act : ∀ i, i ∈ T ↔ dirichletEig0 U i < k^2 := by
    intro l
    unfold T
    rw [Finset.mem_filter]
    exact and_iff_right_of_imp fun hl => Classical.byContradiction fun hn => hl.not_ge (hs l hn).1
  have he : ∀ᶠ j in atTop, ∀ i ∈ S, i ∈ T ↔ dirichletEig0 (W j) i < k^2 := by
    rw [Finset.eventually_all]
    intro l _
    rcases lt_or_gt_of_ne (ht.no_threshold hb h.domain hk dis l) with hlt | hgt
    · filter_upwards [(h.eigen l).eventually_lt_const hlt] with j hj
      exact iff_of_true ((act l).mpr hlt) hj
    · filter_upwards [(h.eigen l).eventually_const_lt hgt] with j hj
      exact iff_of_false (mt (act l).mp hgt.not_gt) hj.not_gt
  obtain ⟨j, hj, hv, he', he''⟩ := (he.and h.enlarged).exists
  have hact : ∀ l, l ∈ T ↔ dirichletEig0 (W j) l < k^2 := by
    intro l
    by_cases ha : l ∈ S
    · exact hj _ ha
    · exact iff_of_false (mt (act l).mp (hs l ha).1.not_gt) ((hs l ha).2 j).not_gt
  exact ht.enlargement hb (hw j) h.domain (hu j) hk dis act hact hv (fun l _ => he' l)
    ⟨0, (act _).mpr hzero, he''⟩ (hc j)

/-- Remaining geometry and spectral continuity at the top face. In the thin
case a high section has no active modes. In the thick case the sections can
be sampled from any prescribed conull set of heights. -/
def Faces (d : ℕ) : Prop :=
  ∀ (V : Domain d) (F : Frame d) (k : ℝ), Smooth V → Convex ℝ V → F.p = 1 → 0 < k →
    ∀ G : Set (Euc F.p), (∀ᵐ y, y ∈ G) →
      (∃ y ∈ G, (F.fiber V y).Nonempty ∧ ∀ i, k^2 ≤ dirichletEig0 (F.fiber V y) i) ∨
      ∃ (y : ℕ → Euc F.p) (U : Domain F.m),
        (∀ j, y j ∈ G) ∧ (∀ j, (F.fiber V (y j)).Nonempty) ∧
        FaceLimit (fun j => F.fiber V (y j)) U k

theorem HalfOrder.positive (ho : HalfOrder d) (hf : Faces d) (dis : Discrete (d-1))
    {V : Domain d} (hv : Smooth V) (hc : Convex ℝ V) (F : Frame d) (hp : F.p = 1)
    (hk : 0 < k) (hi : Integrable (F.density V k)) : 0 < F.profile V k := by
  have hm : F.m = d - 1 := by have := F.dim; omega
  have hb : ∀ y, (F.fiber V y).Nonempty → Bound d (F.fiber V y) :=
    fun y hy => ho.bound hm (F.fiber_domain hv.1 hy) (F.fiber_convex hc y)
  apply F.positive_of_no_contact hv.1 hk hi
  · apply Eventually.of_forall
    intro y
    by_cases hy : (F.fiber V y).Nonempty
    · unfold Frame.density
      rw [hp]
      exact hb y hy _ hk
    · simp [Frame.density, sectionSum, phase, not_nonempty_iff_eq_empty.mp hy, rieszMean, vol]
  · intro he
    have hg : ∀ᵐ y, y ∈ {y | Contact d (F.fiber V y) k} := by
      filter_upwards [he] with y hy
      unfold Frame.density at hy
      rw [hp] at hy
      exact hy
    rcases hf V F k hv hc hp hk _ hg with ⟨y, hy, hn, hz⟩ | ⟨y, W, hy, hn, hw⟩
    · obtain ⟨i, hi'⟩ := Contact.active hy (F.fiber_domain hv.1 hn) hk
      exact hi'.not_ge (hz i)
    · exact hw.no_contacts (fun j => F.fiber_domain hv.1 (hn j))
        (by rw [hm]; exact dis) hk (ho.bound hm hw.domain hw.convex)
        (fun j => hb _ (hn j)) hy

end Stacks.Stretch
end
