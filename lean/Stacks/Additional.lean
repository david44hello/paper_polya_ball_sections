-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PartASmooth
public import Stacks.Universal

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum
open scoped ENNReal
namespace Stacks.Paper

/-- B5.1 for all positive frequencies. -/
theorem B5_1 {U A B : Domain} (h : U.Splits A B) (hq : 2 ≤ B.dim)
    {k : ℝ} (hk : 0 < k) : U.Comparison A B k :=
  Moment.comparison Moment.weighted Moment.gradient h hq hk

/-- B7.1 in frequency units, allowing any positive cutoff. -/
theorem B7_1 {A B U : Domain} {k θ : ℝ} (hd : 2 ≤ A.dim) (hs : U.Splits A B)
    (hB : B.dim = 1) (hk : 0 < k) (hθ : 0 ≤ θ)
    (hrange : θ ≤ 0.004 ∨ (θ ≤ 0.065 ∧ 15 ≤ (A.dim : ℝ)/2))
    (hgap : ∀ u : ℝ, 0 < u → u ≤ k →
      -θ * A.meanDeficit 1 k * k^2 / u^2 ≤ A.deficit u) :
    U.LineStep A k :=
  Half.line_step hd (Separation.separated (Regroup.splits_symm hs)) hB hk hθ hrange hgap
    (Domain.line_count hB)

/-- B4.2 at the product time with the explicit mixture. -/
theorem B4_2 (A B : Domain) (hq : 2 ≤ B.dim) (t : ℝ) (ht : 0 < t) :
    -B.deficit (Real.sqrt t) ≤ Moment.errorAt A B.dim (Moment.isotropic A B) t :=
  Moment.lemma_B4_2 Moment.weighted A B hq ht

open Stretch

/-- Lemma A4.1. The frequency in units of the shortest singular value
tends to a finite positive limit. The chosen long directions may grow
at different rates. The conclusion holds along the given sequence. -/
theorem A4_1_limit {d : ℕ} (x : ℕ → Test d) (U : Stretch.Domain d) (F : Frame d) (k : ℝ)
    (hu : Limit x U) (hk : 0 < k) (ht : Tendsto (fun j => (x j).freq) atTop (𝓝 k))
    (C : ℕ → (Euc F.m × Euc F.p) ≃L[ℝ] Euc d) (L : ℕ → Fin F.p → ℝ)
    (hC : ∀ z, Tendsto (fun j => C j z) atTop (𝓝 (F.chart z)))
    (hL : ∀ i, Tendsto (fun j => L j i) atTop atTop)
    (hmetric : ∀ᶠ j in atTop, (∀ i, 0 < L j i) ∧ ∀ v w,
      ‖Bounded.normalized (x j) (C j (v,w))‖^2 =
        ‖v‖^2 + ∑ i : Fin F.p, (L j i)^2 * (w i)^2) :
    Integrable (F.density U k) ∧
    Tendsto (fun j => count (x j).D (x j).k / ∏ i, L j i) atTop (𝓝 (F.model U k)) := by
  obtain ⟨h⟩ := Boxes.comparisons sard_surface x U F k hu hk ht C L hC hL hmetric
  exact ⟨h.integrable, h.limit⟩

/-- Lemma A4.1 for a fixed frame and a fixed positive frequency. -/
theorem A4_1_ray {d : ℕ} {U : Stretch.Domain d} (hu : Smooth U) (F : Frame d)
    {k : ℝ} (hk : 0 < k) :
    Tendsto (fun n => (Infimum.ray F hu.1 hk n).deficit) atTop (𝓝 (F.profile U k)) :=
  SmoothPart.ray sard_surface hu F hk

/-- A8.1 in dimension three. Every invertible linear map is allowed. -/
theorem A8_1_three (oneTerm : Short.LocalDirichlet 3)
    (clusters : Short.LocalSlices 3) (riesz : Short.FrozenLaw 3)
    (trace : Micro.GraphTrace 3) (measures : Micro.DirichletMeasures 3)
    (paths : Micro.Propagates 3) :
    ∃ (n : ℕ) (ε : ℝ), 0 < ε ∧ ∀ x : Test 3, Smooth x.U →
      Near (ball 3) x.U n → x.Gap ε :=
  (A8_1 oneTerm clusters riesz trace measures paths le_rfl).three

open Abel

/-- A6.1 with the full law of the squared section radii on real heights. -/
theorem A6_1 {m : ℕ} (oneTerm : Short.LocalDirichlet (m+1))
    (clusters : Short.LocalSlices (m+1)) (riesz : Short.FrozenLaw (m+1))
    (trace : Micro.GraphTrace (m+1)) (measures : Micro.DirichletMeasures (m+1))
    (paths : Micro.Propagates (m+1)) (hm : 0 < m) (C : Slabs.Chart m)
    {V : Stretch.Domain (m+1)} {K : Stretch.Domain m} {r w g : ℝ → ℝ}
    (hV : Smooth V) (ho : IsOpen K) (hb : Bornology.IsBounded K) (hne : K.Nonempty)
    (hr : AEMeasurable r (heightMeasure C V)) (hp : ∀ᵐ y ∂heightMeasure C V, 0 < r y)
    (hs : ∀ᵐ y ∂heightMeasure C V, ∃ q, slice C V y = translateSet (dilateSet (r y) K) q)
    (hw : AEMeasurable w (volume.restrict (Ioo 0 1)))
    (hn : ∀ᵐ s ∂volume.restrict (Ioo 0 1), 0 ≤ w s)
    (he : (heightMeasure C V).map (fun y => (r y)^2) =
      (volume.restrict (Ioo 0 1)).withDensity (fun s => ENNReal.ofReal (w s)))
    (hg : AntitoneOn g (Ioo 0 1))
    (hrep : ∀ᵐ s ∂volume.restrict (Ioo 0 1), √((1-s)/s) * w s = g s)
    :
    ∃ L₀ ε : ℝ, 1 ≤ L₀ ∧ 0 < ε ∧ ∀ L ≥ L₀, ∀ k : ℝ, 0 < k →
      count (axial C L '' V) k ≤ c (m+1) * vol (axial C L '' V) * k^(m+1) -
        ε * (vol (axial C L '' V) * k^(m+1)) / (1 + k) := by
  have ht := Micro.dirichlet_models (by omega : 2 ≤ m+1) oneTerm clusters riesz trace measures paths
  have := heightMeasure_finite hm C hV.1
  have h := sections_of_chart hm ⟨ho, hb, ho.measure_pos volume hne⟩
    (Law.of_map hr hp hw hn he hg hrep) hs
  simpa only [stretch_frame] using
    Splitting.abel (frame_orthogonal hm C) hV h (ht.patches sard_surface) (Boxes.comparisons sard_surface)

end Stacks.Paper
