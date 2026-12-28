-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.InfimumEdge

@[expose] public section

noncomputable section
namespace Stacks.Infimum

open Drum MeasureTheory Filter Set Topology Stacks.Stretch
open scoped ENNReal ContDiff
open Classical

/-!
## The scalar diagonal and the choice of chart

The selected profiles have the prescribed block sizes and finite
stretches. Their orientations can vary. For a single prescribed
orientation we obtain a uniform lower estimate. Minimizing over
orientations gives the exact geometric limit.
-/

variable {d : ℕ} {U : Set (Euc d)} {f : Euc d → ℝ} {F G : Frame d} {k : ℝ}

/-- On each prescribed scalar ray, the selected profile requires no
change of block dimensions or of the finite singular values. -/
theorem ray_profile (box : SplitBoxes d) (hu : Smooth U) (F : Frame d) (hk : 0 < k) :
    ∃ G : Frame d, SameAxes F G ∧ G.profile U k ≤ F.profile U k ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => (ray F hu.1 hk (φ n)).deficit) atTop (𝓝 (G.profile U k)) := by
  have hf : Tendsto (fun j => (ray F hu.1 hk j).freq) atTop (𝓝 k) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [ray_large F] with j hj
    rw [Test.freq, ray, scalar_short _ _ _ _ hj, one_mul]
    rfl
  obtain ⟨G, φ, ha, hφ, _, h⟩ := split_profile box (ray_limit F hu hk) (ray_split F hu.1 hk) hk hf
  refine ⟨G, fits_ray ha, ?_, φ, hφ, h⟩
  by_contra! hn
  obtain ⟨t, ht, ht'⟩ := exists_between hn
  obtain ⟨n, h1, h2⟩ := ((h.eventually_const_lt ht').and
    ((scale_limit.comp hφ.tendsto_atTop).eventually (scalar_upper F hu.1 hk ht))).exists
  exact h1.not_ge (h2 (scale_pos _)).le

/-- Explicit form of the diagonal with stretches at least j, accuracy
1 / (j + 1), and the exact edge for the original frame. A selected chart may
depend on j, while the axes and original domain do not. -/
theorem scalar_diagonal (tr : LocalPatches d) (box : SplitBoxes d) (ar : LinearArea d)
    (hu : Smooth U) (hf : Defines U f) (F : Frame d)
    {k : ℕ → ℝ} (hk : ∀ j, 0 < k j) (hkt : Tendsto k atTop atTop) :
    ∃ (G : ℕ → Frame d) (i : ℕ → ℕ),
      (∀ j, j ≤ i j ∧ SameAxes F (G j) ∧ (G j).profile U (k j) ≤ F.profile U (k j) ∧
        |(ray F hu.1 (hk j) (i j)).deficit - (G j).profile U (k j)| < 1 / ((j : ℝ) + 1)) ∧
      Tendsto (fun j => (ray F hu.1 (hk j) (i j)).deficit) atTop (𝓝 (edge F U f)) ∧
      Tendsto (fun j => (G j).profile U (k j)) atTop (𝓝 (edge F U f)) := by
  choose G ha hb φ hφ hl using fun j => ray_profile box hu F (hk j)
  have h (j : ℕ) : ∃ i, j ≤ i ∧
      |(ray F hu.1 (hk j) i).deficit - (G j).profile U (k j)| < 1 / ((j : ℝ) + 1) := by
    obtain ⟨n, hn, hh⟩ := (((hφ j).tendsto_atTop.eventually (eventually_ge_atTop j)).and
      (Metric.tendsto_nhds.mp (hl j) (1 / ((j : ℝ) + 1)) (by positivity))).exists
    exact ⟨φ j n, hn, by rwa [Real.dist_eq] at hh⟩
  choose i hi hi' using h
  have ht := scalar_high tr ar hu hf F (fun j => scale_pos (i j)) hk
    (scale_limit.comp (tendsto_atTop_mono hi tendsto_id)) hkt
  refine ⟨G, i, fun j => ⟨hi j, ha j, hb j, hi' j⟩, ht, ?_⟩
  have hd : Tendsto (fun j => (ray F hu.1 (hk j) (i j)).deficit - (G j).profile U (k j))
      atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hε] with j hj
    rw [Real.dist_eq, sub_zero]
    exact (hi' j).trans hj
  have ht' : Tendsto (fun j => (ray F hu.1 (hk j) (i j)).deficit) atTop (𝓝 (edge F U f)) := ht
  simpa only [sub_zero, sub_sub_cancel] using ht'.sub hd

theorem edge_positive (ar : LinearArea d) (hu : Smooth U) (hf : Defines U f) (F : Frame d) :
    0 < edge F U f := by
  exact boundary_pos (ray_limit F hu one_pos)
    (edge_limit ar F hu hf scale_pos (fun _ => one_pos) scale_limit)

/-- A uniform one-sided estimate at high frequency in every prescribed
frame. The stretch required in `scalar_upper` may depend on the frame
and frequency. -/
theorem high_lower (tr : LocalPatches d) (ar : LinearArea d)
    (hu : Smooth U) (hf : Defines U f) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k : ℝ in atTop, ∀ F : Frame d, edge F U f - ε ≤ F.profile U k := by
  obtain ⟨K, hK⟩ := uniform_weyl tr.traces hu.singleton (ε / 4) (by positivity)
  filter_upwards [eventually_ge_atTop K, eventually_ge_atTop (1 : ℝ)] with k hk hk'
  intro F
  have hk0 : 0 < k := one_pos.trans_le hk'
  have ht := edge_limit ar F hu hf scale_pos (fun _ => hk0) scale_limit
  by_contra! hn
  obtain ⟨j, hj, hl, ha, hb⟩ := ((ray_large F).and ((tendsto_atTop.mp scale_limit K).and
    ((ht.eventually_const_lt (sub_lt_self _ (by positivity : 0 < ε / 4))).and
      (scale_limit.eventually (scalar_upper F hu.1 hk0 hn))))).exists
  let x := ray F hu.1 hk0 j
  have hx : x.freq = k := by
    dsimp only [x, ray]
    rw [Test.freq, scalar_short _ _ _ _ hj, one_mul]
    rfl
  have hs : x.ratio 1 = scale j := scalar_ratio hu.1 hk0 le_rfl F.hp (scale_pos j) hj
  have herr : x.err ≤ ε / 4 := (le_abs_self _).trans
    (hK x rfl (by rwa [hx]) (.inl (by rwa [hs])))
  have hi := hb (scale_pos j)
  change x.deficit < edge F U f - ε at hi
  change edge F U f - ε / 4 < x.boundaryCoeff at ha
  rw [deficit_eq, hx] at hi
  have hp := edge_positive ar hu hf F
  have h1 : 1 + k⁻¹ ≤ 2 := by linarith [inv_le_one_of_one_le₀ hk']
  have h2 : 1 ≤ 1 + k⁻¹ := by simp [hk0.le]
  have h3 : edge F U f - ε ≤ (1 + k⁻¹) * (edge F U f - ε / 2) := by
    rw [mul_sub]
    nlinarith [mul_le_mul_of_nonneg_right h1 he.le, mul_le_mul_of_nonneg_right h2 hp.le]
  exact hi.not_ge (h3.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity)))

/-- The sharp high-frequency statement after minimizing over orientations
only, keeping U, p and all finite stretches fixed. -/
theorem orientation_limit (tr : LocalPatches d) (box : SplitBoxes d) (ar : LinearArea d)
    (hu : Smooth U) (hf : Defines U f) (F : Frame d) :
    let A := {G : Frame d | SameAxes F G}
    let E := (fun G => edge G U f) '' A
    let P := fun k => (fun G : Frame d => G.profile U k) '' A
    E.Nonempty ∧ BddBelow E ∧ (∀ᶠ k in atTop, (P k).Nonempty ∧ BddBelow (P k)) ∧
      Tendsto (fun k => sInf (P k)) atTop (𝓝 (sInf E)) := by
  intro A E P
  have ha : F ∈ A := ⟨rfl, fun i j h => congrArg F.B (Fin.ext h)⟩
  have hn : E.Nonempty := ⟨_, F, ha, rfl⟩
  have hp (k) : (P k).Nonempty := ⟨_, F, ha, rfl⟩
  have hb : BddBelow E := by
    refine ⟨0, ?_⟩
    rintro _ ⟨G, _, rfl⟩
    exact (edge_positive ar hu hf G).le
  have hl {ε : ℝ} (he : 0 < ε) :
      ∀ᶠ k in atTop, sInf E - ε ∈ lowerBounds (P k) := by
    filter_upwards [high_lower tr ar hu hf he] with k h
    rintro _ ⟨G, hg, rfl⟩
    exact (sub_le_sub_right (csInf_le hb (show edge G U f ∈ E from ⟨G, hg, rfl⟩)) ε).trans
      (h G)
  have hm : ∀ᶠ k in atTop, (P k).Nonempty ∧ BddBelow (P k) := by
    filter_upwards [hl one_pos] with k h
    exact ⟨hp k, _, h⟩
  refine ⟨hn, hb, hm, tendsto_order.mpr ⟨?_, ?_⟩⟩
  · intro a h
    filter_upwards [hl (half_pos (sub_pos.mpr h))] with k hk
    exact lt_of_lt_of_le (by linarith) (le_csInf (hp k) hk)
  intro b h
  obtain ⟨_, ⟨G, hg, rfl⟩, hg'⟩ := exists_lt_of_csInf_lt hn h
  by_contra h'
  have hex (n : ℕ) : ∃ k : ℝ, scale n ≤ k ∧ (P k).Nonempty ∧ BddBelow (P k) ∧
      ¬ sInf (P k) < b := by
    obtain ⟨k, h1, h2, h3⟩ := ((not_eventually.mp h').and_eventually
      ((eventually_ge_atTop (scale n)).and hm)).exists
    exact ⟨k, h2, h3.1, h3.2, h1⟩
  choose k hk _ hb' hbad using hex
  obtain ⟨H, hH, ht⟩ := edge_diagonal tr box ar hu hf G
    (fun n => (scale_pos n).trans_le (hk n)) (tendsto_atTop_mono hk scale_limit)
  obtain ⟨n, hn'⟩ := (ht.eventually_lt_const hg').exists
  have hh : H n ∈ A := by
    have h1 : SameAxes F G := hg
    have h2 := hH n
    refine ⟨h2.1.trans h1.1, ?_⟩
    intro i j hij
    have hdim : F.m = G.m := by have := F.dim; have := G.dim; have := h1.1; omega
    exact (h1.2 i (Fin.cast hdim i) rfl).trans (h2.2 _ j hij)
  exact hbad n ((csInf_le (hb' n) ⟨H n, hh, rfl⟩).trans_lt hn')

end Stacks.Infimum
end
