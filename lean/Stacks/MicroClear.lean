-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.MicroLocalizes

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Packets Stacks.FreeWave Metric
open scoped ContDiff RealInnerProductSpace FourierTransform
namespace Stacks.Micro
variable {d : ℕ} {D : Set (Euc d)} {k : ℝ} (S : Patch.Spectrum D k)
    {v : Euc d → ℝ} {w : Euc d} {A : ℝ}

open Stacks.Short Stacks.Polytope Stacks.Billiard
variable {U : ℕ → Set (Euc d)} {q R : ℕ → ℝ}
    (T : ∀ j, Patch.Spectrum (U j) (q j))

variable {E : Set (Euc d)} {Γ : Travel d} {r a b : ℝ}

theorem room (hv : v ∈ testFunctions D) (b : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ tsupport v, ‖x‖ + b < r := by
  obtain ⟨M,hM,hk⟩ := hv.2.1.isCompact.isBounded.subset_closedBall_lt 0 (0:Euc d)
  refine ⟨M+|b|+1,by positivity,fun x hx => ?_⟩
  linarith [mem_closedBall_zero_iff.mp (hk hx),le_abs_self b]

theorem cap_drift (hΓ : UnitPaths E Γ) (hw : ∀ z, z ∉ D → ∀ s : ℝ, z + s • w ∉ D)
    (he : ∀ x : Euc d, ‖x‖ ≤ r+4 → (x ∈ E ↔ x ∈ D))
    (hu : ∀ x ∈ tsupport v, ‖x‖ + b < r)
    (hv : tsupport v ⊆ D) (ha : 0 < a) (hb : 0 < b) (dir : Direction d)
    (hm : ∀ x ∈ tsupport v, ∀ y ∈ tsupport v, (x,y,dir) ∉ drift w a) :
    ∀ x ∈ tsupport v, ∀ y ∈ tsupport v, (x,y,dir) ∉ same Γ a b := by
  have hm' (z) (hz : z ∈ tsupport v) : z ∈ E :=
    (he z (by linarith only [hb,hu z hz])).mpr (hv hz)
  rintro x hx y hy ⟨t,ht,hxy⟩
  have hp := ha.trans_le ht.1
  obtain ⟨X,V,hX,h₁,h₂,h₃,_,hd⟩ := hΓ.tracks x (hm' x hx) y (hm' y hy)
    dir.val dir.val t hp hxy
  have hh := track_axis hX hw he hp.le (fun s hs => by
    have hdist := hd s hs
    rw [dist_eq_norm] at hdist
    linarith only [hdist,norm_sub_norm_le (X s) x,hu x hx,hs.2,ht.2])
  rw [h₁,h₂,h₃] at hh
  apply hm x hx y hy
  change a*|⟪dir.val,w⟫| ≤ |⟪y,w⟫-⟪x,w⟫|
  rw [hh,add_sub_cancel_left,abs_mul,abs_of_pos hp]
  exact mul_le_mul_of_nonneg_right ht.1 (abs_nonneg _)

theorem scatter_part (H : LocalWalls U D) (dir : Direction d)
    (hv : v ∈ testFunctions D) (hg : Localizes E Γ) (hr : 0 < r) (hb : 0 < b)
    (he : ∀ x : Euc d, ‖x‖ ≤ r+4 → (x ∈ E ↔ x ∈ D))
    (hu : ∀ x ∈ tsupport v, ‖x‖ + b < r)
    (hm : ∀ x ∈ tsupport v, ∀ y ∈ tsupport v, (x,y,dir) ∉ same Γ a b)
    (l : ℕ → ℝ) (hl : Tendsto l atTop atTop) (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᵐ t : ℝ, |2*π*t| ∈ Icc a b →
      Tendsto (fun j => together (T (φ (ψ j))) v (l (φ (ψ j)) • dir.val) t) atTop (𝓝 0) := by
  have ht := local_scatter (a := a) (b := b) (R := l ∘ φ) (r := r)
    (fun j => T (φ j)) (restrictWalls H hφ) hv dir (hl.comp hφ.tendsto_atTop) hg hr hb he hu hm
  simpa only [Function.comp_def] using ht

theorem cylinder_clear (H : LocalWalls U D) (h : WindowLaw d) (hc : AdmitsCaps D)
    (hn : w ≠ 0) (hw : ∀ z, z ∉ D → ∀ s : ℝ, z + s • w ∉ D) :
    Separated T D := by
  intro a b ha hb
  refine ⟨drift w a,drift_closed _ _,.of_forall fun x _ => drift_clear hn ha x,?_⟩
  intro dir v hv hm R hl φ hφ
  obtain ⟨r,hr,hu⟩ := room hv b
  obtain ⟨E,hs,he⟩ := hc (r+4)
  obtain ⟨Γ,hΓ,hg⟩ := h _ hs
  have hp := cap_drift hΓ hw he hu hv.2.2 ha hb dir hm
  exact scatter_part T H dir hv hg hr hb he hu hp R hl φ hφ

theorem ell_smooth {A : Shape d} {z : Euc d} (H : LocalWalls U (ell A z)) :
    Stretch.Smooth (ell A z) := by
  have hs : Bornology.IsBounded (ell A z) := by
    have he : ell A z = (fun y => A.symm (y-z)) '' ball 0 1 := by
      ext x
      constructor
      · intro h
        exact ⟨z + A x,mem_ball_zero_iff.mpr h,by simp⟩
      rintro ⟨u,hu,rfl⟩
      change ‖z + A (A.symm (u-z))‖ < 1
      rw [A.apply_symm_apply,add_comm,sub_add_cancel]
      exact mem_ball_zero_iff.mp hu
    rw [he]
    exact ((isCompact_closedBall (0 : Euc d) 1).image
      (show Continuous (fun y => A.symm (y-z)) by fun_prop)).isBounded.subset
      (image_mono ball_subset_closedBall)
  have hn : (ell A z).Nonempty := by
    refine ⟨A.symm (-z),?_⟩
    change ‖z + A (A.symm (-z))‖ < 1
    simp
  exact ⟨⟨H.op,hs,H.op.measure_pos _ hn⟩,
    hs.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure,H.f,H.limit⟩

end Stacks.Micro
