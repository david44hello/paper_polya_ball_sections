-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.InfimumWeyl

@[expose] public section

noncomputable section
namespace Stacks.Infimum

open Drum MeasureTheory Filter Set Topology Stacks.Stretch
open scoped ENNReal ContDiff
open Classical

/-!
## Inner approximation of a single section

At any fixed base point, a compact subset of the fiber extends over
a small ball in the base. This gives an inner exhaustion to which
the variational definition of the eigenvalues applies directly.
-/

variable {d m p : ℕ} {U : Set (Euc d)} {k : ℝ}

def modes (p : ℕ) (X : Set (Euc m)) (k : ℝ) (j : ℕ) :=
  (max (k^2 - dirichletEig0 X j) 0) ^ ((p : ℝ) / 2)

theorem sections_eq (hp : 0 < p)
    {X : Set (Euc m)} (hx : IsBoundedPosOpen X) {s : Finset ℕ}
    (hs : ∀ j, dirichletEig0 X j < k^2 → j ∈ s) :
    sectionSum p X k = c p * ∑ j ∈ s, modes p X k j := by
  have hp' : 0 < (p : ℝ) / 2 := by positivity
  rw [sectionSum, rieszMean, ite_eq_right (nonempty_of_measure_ne_zero hx.2.2.ne').ne_empty,
    tsum_eq_sum (s := s)]
  · rfl
  intro j hj
  rw [max_eq_right (sub_nonpos.mpr (le_of_not_gt (mt (hs j) hj))),
    Real.zero_rpow hp'.ne']

theorem sections_nonneg (p : ℕ) (X : Set (Euc m)) (k : ℝ) : 0 ≤ sectionSum p X k := by
  apply mul_nonneg (c_pos _).le
  unfold rieszMean
  split
  · exact le_rfl
  exact tsum_nonneg fun _ => Real.rpow_nonneg (le_max_right _ _) _

theorem sections_mono (hm : 1 ≤ m) (hp : 0 < p) {X Y : Set (Euc m)}
    (ho : IsOpen X) (hy : IsBoundedPosOpen Y) (hxy : X ⊆ Y) (k : ℝ) :
    sectionSum p X k ≤ sectionSum p Y k := by
  rcases X.eq_empty_or_nonempty with rfl | hn
  · simpa [sectionSum, rieszMean] using sections_nonneg p Y k
  let D : Stacks.Domain := ⟨m, hm, Y, hy.isFiniteVolOpen⟩
  have he := dirichletEig0_anti_domain hm ho hn hxy
  have hx : IsBoundedPosOpen X := ⟨ho, hy.2.1.subset hxy, ho.measure_pos _ hn⟩
  rw [sections_eq hp hx (s := D.active (k^2)) (fun j hj =>
      D.mem_active.mpr ((he j).trans_lt hj)),
    sections_eq hp hy (s := D.active (k^2)) (fun _ => D.mem_active.mpr)]
  apply mul_le_mul_of_nonneg_left _ (c_pos p).le
  refine Finset.sum_le_sum fun j _ => ?_
  unfold modes
  gcongr
  exact he j

/-- Inner exhaustion needs no regularity of the boundary. A finite basis
has a compact union of supports on which every test in its span is supported. -/
theorem eigen_exhaustion (hd : 1 ≤ d) (hu : IsBoundedPosOpen U)
    {X : ℕ → Set (Euc d)} (ho : ∀ n, IsOpen (X n)) (hs : ∀ n, X n ⊆ U)
    (hc : ∀ K ⊆ U, IsCompact K → ∀ᶠ n in atTop, K ⊆ X n) (j : ℕ) :
    Tendsto (fun n => dirichletEig0 (X n) j) atTop (𝓝 (dirichletEig0 U j)) := by
  obtain ⟨x, hx⟩ := nonempty_of_measure_ne_zero hu.2.2.ne'
  rw [tendsto_order]
  constructor
  · intro a ha
    filter_upwards [hc {x} (singleton_subset_iff.mpr hx) isCompact_singleton] with n hn
    exact ha.trans_le (dirichletEig0_anti_domain hd (ho n)
      ⟨x, hn (mem_singleton _)⟩ (hs n) j)
  intro b hb
  obtain ⟨a, ⟨W, hw, hr, he⟩, ha⟩ :=
    exists_lt_of_csInf_lt (eigSet_nonempty hd hu.1 ⟨x, hx⟩ j) hb
  have : Module.Finite ℝ W := Module.finite_of_finrank_pos (by omega : 0 < Module.finrank ℝ W)
  let B := Module.finBasisOfFinrankEq ℝ W hr
  let K := ⋃ i, tsupport (B i).val
  have hk : IsCompact K := isCompact_iUnion fun i => (hw (B i).property).2.1
  have hku : K ⊆ U := iUnion_subset fun i => (hw (B i).property).2.2
  filter_upwards [hc K hku hk] with n hn
  refine lt_of_le_of_lt (Drum.UpperTrial.coreBound W ?_ hr he) ha
  intro u hu'
  have ht : (⊤ : Submodule ℝ W) ≤ (testFunctions (X n)).comap W.subtype := by
    rw [← B.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    obtain ⟨h₁, h₂, h₃⟩ := hw (B i).property
    exact ⟨h₁, h₂, fun z hz => hn (mem_iUnion.mpr ⟨i, hz⟩)⟩
  exact ht (show (⟨u, hu'⟩ : W) ∈ (⊤ : Submodule ℝ W) from trivial)

theorem sections_exhaustion (hd : 1 ≤ d) (hp : 0 < p) (hu : IsBoundedPosOpen U)
    {X : ℕ → Set (Euc d)} (ho : ∀ n, IsOpen (X n)) (hs : ∀ n, X n ⊆ U)
    (hc : ∀ K ⊆ U, IsCompact K → ∀ᶠ n in atTop, K ⊆ X n) (k : ℝ) :
    Tendsto (fun n => sectionSum p (X n) k) atTop (𝓝 (sectionSum p U k)) := by
  let D : Stacks.Domain := ⟨d, hd, U, hu.isFiniteVolOpen⟩
  let s := D.active (k^2)
  obtain ⟨x, hx⟩ := D.inhabited_set
  rw [sections_eq hp hu (s := s) (fun _ => D.mem_active.mpr)]
  have ht (j) : Tendsto (fun n => modes p (X n) k j) atTop (𝓝 (modes p U k j)) :=
    ((tendsto_const_nhds.sub (eigen_exhaustion hd hu ho hs hc j)).max
      tendsto_const_nhds).rpow_const (.inr (by positivity))
  refine ((tendsto_finsetSum s (fun j _ => ht j)).const_mul _).congr' ?_
  filter_upwards [hc {x} (singleton_subset_iff.mpr hx) isCompact_singleton] with n hn
  have hne : (X n).Nonempty := ⟨x, hn (mem_singleton _)⟩
  have hx' : IsBoundedPosOpen (X n) := ⟨ho n, hu.2.1.subset (hs n), (ho n).measure_pos _ hne⟩
  exact (sections_eq hp hx' (s := s) (fun j hj => D.mem_active.mpr
    ((dirichletEig0_anti_domain hd (ho n) hne (hs n) j).trans_lt hj))).symm

structure Patch (F : Frame d) (U : Set (Euc d)) where
  X : Set (Euc F.m)
  ho : IsOpen X
  y : Euc F.p
  r : ℝ
  hr : 0 < r
  inside : X ×ˢ Metric.ball y r ⊆ F.body U

namespace Patch

variable {F : Frame d} (P : Patch F U)

def base := Metric.ball P.y P.r
def height (k : ℝ) := sectionSum F.p P.X k

theorem fiber {z : Euc F.p} (hz : z ∈ P.base) : P.X ⊆ F.fiber U z :=
  fun _ hx => P.inside ⟨hx, hz⟩

theorem bound (hu : IsBoundedPosOpen U) : Bornology.IsBounded P.X := by
  have hi := P.fiber (Metric.mem_ball_self P.hr)
  rcases P.X.eq_empty_or_nonempty with he | hn
  · rw [he]; exact Bornology.isBounded_empty
  exact (F.fiber_domain hu (hn.mono hi)).2.1.subset hi

theorem le_density (hu : IsBoundedPosOpen U) {z : Euc F.p} (hz : z ∈ P.base) (k : ℝ) :
    P.height k ≤ F.density U k z := by
  rcases P.X.eq_empty_or_nonempty with he | hn
  · simpa [height, he, sectionSum, rieszMean, Frame.density] using
      sections_nonneg F.p (F.fiber U z) k
  exact sections_mono F.hm F.hp P.ho (F.fiber_domain hu (hn.mono (P.fiber hz))) (P.fiber hz) k

end Patch

theorem patches_approximate (F : Frame d) (hu : IsBoundedPosOpen U) (z : Euc F.p)
    {t : ℝ} (ht : 0 ≤ t) (h : t < F.density U k z) :
    ∃ P : Patch F U, z ∈ P.base ∧ t < P.height k := by
  have hn : (F.fiber U z).Nonempty := by
    by_contra! he
    simp [Frame.density, he, sectionSum, rieszMean] at h
    exact h.not_ge ht
  let r := fun n : ℕ => 1 / (n + 1 : ℝ)
  have hr (n) : 0 < r n := by unfold r; positivity
  let W := fun n => {x | ∀ y ∈ Metric.ball z (r n), (x, y) ∈ F.body U}
  let X := fun n => interior (W n)
  have hs (n) : X n ⊆ F.fiber U z :=
    fun _ hx => (show _ ∈ W n from interior_subset hx) z (Metric.mem_ball_self (hr n))
  have hc : ∀ K ⊆ F.fiber U z, IsCompact K → ∀ᶠ n in atTop, K ⊆ X n := by
    intro K hk hk'
    obtain ⟨A, B, ha, hb, hi, hj, hab⟩ := generalized_tube_lemma hk' (isCompact_singleton (x := z))
      (F.body_open hu) (show K ×ˢ {z} ⊆ F.body U by
        rintro ⟨a, b⟩ ⟨ha', hb'⟩
        change b = z at hb'
        subst b
        exact hk ha')
    obtain ⟨δ, hδ, hd⟩ := Metric.isOpen_iff.mp hb z (hj (mem_singleton _))
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hδ] with n hδ'
    exact hi.trans (interior_maximal (fun _ hx _ hy =>
      hab ⟨hx, hd (Metric.ball_subset_ball hδ'.le hy)⟩) ha)
  obtain ⟨n, h'⟩ := ((sections_exhaustion F.hm F.hp (F.fiber_domain hu hn)
    (fun _ => isOpen_interior) hs hc k).eventually_const_lt h).exists
  refine ⟨⟨X n, isOpen_interior, z, r n, hr n, ?_⟩, Metric.mem_ball_self (hr n), h'⟩
  exact fun ⟨x, y⟩ hxy => (show x ∈ W n from interior_subset hxy.1) y hxy.2

end Stacks.Infimum
end
