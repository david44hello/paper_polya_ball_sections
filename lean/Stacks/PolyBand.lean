-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PolyBoxes

@[expose] public noncomputable section

open Drum Set MeasureTheory Filter Topology
namespace Stacks.Polytope
open Stretch
variable {d M : ℕ} {R k : ℝ} {P : Body d M}

theorem Position.frequency (H : Position P k R) (hk : 0 < k)
    {a b : ℝ} (h : k * P.inradius ∈ Icc a b) : H.x.freq ∈ Icc (a/R) b := by
  rw [Test.freq,H.freq]
  constructor
  · rw [div_le_iff₀ (zero_lt_one.trans_le H.large)]
    exact h.1.trans ((mul_le_mul_of_nonneg_left H.upper hk.le).trans_eq (by ring))
  exact (mul_le_mul_of_nonneg_right H.lower hk.le).trans ((mul_comm _ _).le.trans h.2)

theorem Position.long {P : ℕ → Body d M} {k : ℕ → ℝ} (H : ∀ j, Position (P j) (k j) R)
    (h : Tendsto (fun j => (P j).aspect) atTop atTop) :
    Long (fun j => (H j).x) 1 := by
  apply tendsto_atTop.mpr
  intro t
  filter_upwards [h.eventually (eventually_ge_atTop (2*R*t))] with j hj
  exact le_of_mul_le_mul_left (hj.trans (H j).aspect)
    (mul_pos (by norm_num) (zero_lt_one.trans_le (H j).large))

/-- Every sequence in a positive normalized frequency band, with aspect
escaping to infinity, has a subsequence with a strictly sub-Weyl limit.
The section argument is on the limiting normalized convex set. -/
theorem escape {P : ℕ → Body 3 M} {k : ℕ → ℝ} (tw : PlanarCount) {a b : ℝ}
    (ha : 0 < a) (hk : ∀ j, 0 < k j) (hb : ∀ j, k j * (P j).inradius ∈ Icc a b)
    (hl : Tendsto (fun j => (P j).aspect) atTop atTop) :
    ∃ (q : ℝ) (φ : ℕ → ℕ), q < Polytope.c 3 ∧ StrictMono φ ∧
      Tendsto (fun j => (P (φ j)).ratio (k (φ j))) atTop (𝓝 q) := by
  obtain ⟨R,hR,h⟩ := positions 3 M (by decide)
  have H (j) := Classical.choice (h (P j) (k j) (hk j))
  obtain ⟨φ,G,hφ,Hc⟩ := extract (W := fun j => (H j).walls)
    (fun j => (H j).walls_bound) (R := R) (by
      intro j
      rw [← (H j).walls_eq]
      exact (H j).outside)
  obtain ⟨t,ht,ψ,hψ,hk'⟩ := isCompact_Icc.tendsto_subseq
    (x := fun j => (H (φ j)).x.freq) (fun j => (H _).frequency (hk _) (hb _))
  have hp := (div_pos ha (zero_lt_one.trans_le hR)).trans_le ht.1
  let x := fun j => (H (φ (ψ j))).x
  have hU (j) : (x j).U = cell (H (φ (ψ j))).walls := (H _).walls_eq
  have he : Long x 1 := ((Position.long H hl).comp hφ).comp hψ
  obtain ⟨F,ξ,hξ,hlim⟩ := (Hc.comp hψ).escaping hU he hp hk'
  refine ⟨_,φ ∘ ψ ∘ ξ,(Hc.comp hψ).strict tw F hp,hφ.comp (hψ.comp hξ),
    hlim.congr' (Eventually.of_forall fun j => ?_)⟩
  dsimp only [Function.comp_apply,Body.ratio]
  rw [(H _).count_eq,(H _).phase]

theorem band (M : ℕ) (tw : PlanarCount) : Band M := by
  intro a ha b
  by_contra! h
  have bad (j : ℕ) := h (j+1) (by positivity) (1/((j : ℝ)+1)) (by positivity)
  choose P k hk hq hasp hbad using bad
  have hesc : Tendsto (fun j => (P j).aspect) atTop atTop :=
    tendsto_atTop_mono (f := fun j : ℕ => (j : ℝ))
      (fun j => (le_add_of_nonneg_right zero_le_one).trans (hasp j)) tendsto_natCast_atTop_atTop
  obtain ⟨q,φ,hq',hφ,ht⟩ := escape tw ha hk hq hesc
  have hzero : Tendsto (fun j => 1 / ((φ j : ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have hh := le_of_tendsto_of_tendsto ((tendsto_const_nhds (x := Polytope.c 3)).sub hzero)
    ht (Eventually.of_forall fun j => (hbad (φ j)).le)
  rw [sub_zero] at hh
  exact hq'.not_ge hh

/-- The three-dimensional gap and index statements need no additional
section hypotheses after the uniform two-term asymptotic. -/
theorem gap_and_index (hM : 4 ≤ M) (hw : UniformWeyl 3 M) (tw : PlanarCount) :
    UniformGap M ∧ HighIndex M := by
  have hg := uniformGap_of_band hM hw (band M tw)
  exact ⟨hg,highIndex_of_gap hw hg⟩

end Stacks.Polytope
