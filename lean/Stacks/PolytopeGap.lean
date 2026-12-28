-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.PolytopeProfiles
public import Stacks.PolytopeSlab

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Drum
open scoped Pointwise RealInnerProductSpace

namespace Stacks.Polytope

/-! ### Uniformity of the three-dimensional deficit -/

variable {M : ℕ}

namespace Body

variable (P : Body 3 M)

def ratio (k : ℝ) := P.N k / P.phase k

/-- Inclusion in a ball converts a bounded aspect ratio and bounded normalized
frequency into an absolute upper bound on the phase volume. -/
theorem phase_bound {k : ℝ} (hk : 0 < k) :
    P.phase k ≤ unitBallVol 3 * ((P.aspect + 1) * (k * P.inradius))^3 := by
  obtain ⟨x,hx⟩ := P.nonempty
  have hr := P.radius_pos
  have hd : 0 ≤ P.diameter := Metric.diam_nonneg
  have hsub : P.region ⊆ Metric.ball x (P.diameter + P.inradius) :=
    fun _ hy => Metric.mem_ball.mpr
      ((show _ ≤ P.diameter from Metric.dist_le_diam_of_mem P.bounded hy hx).trans_lt
        (lt_add_of_pos_right _ hr))
  have hvol : vol P.region ≤ vol (Metric.ball x (P.diameter + P.inradius)) :=
    measureReal_mono hsub Metric.isBounded_ball.measure_lt_top.ne
  refine (mul_le_mul_of_nonneg_right hvol (pow_pos hk 3).le).trans_eq ?_
  unfold vol aspect unitBallVol
  have hn := add_nonneg hd hr.le
  rw [Measure.addHaar_ball volume _ hn, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hn _)]
  field_simp

theorem large_aspect {k B K : ℝ} (hk : 0 < k) (hK : k * P.inradius ≤ K)
    (h : unitBallVol 3 * ((B+1)*K)^3 + 1 ≤ P.phase k) : B ≤ P.aspect := by
  by_contra! hsmall
  have hr := P.radius_pos
  have ha : 0 ≤ P.aspect := div_nonneg Metric.diam_nonneg hr.le
  have hvol : 0 ≤ unitBallVol 3 := ENNReal.toReal_nonneg
  have hh : P.phase k ≤ unitBallVol 3 * ((B+1)*K)^3 := by
    refine (P.phase_bound hk).trans (mul_le_mul_of_nonneg_left ?_ hvol)
    apply pow_le_pow_left₀ (by positivity)
    exact mul_le_mul (add_le_add_left hsmall.le _) hK (by positivity) (by linarith)
  linarith

end Body

/-- The bracketing input in scale-free variables. After extracting a subsequence
in the escaping family, the limit is the radial section profile. This is the
part that needs geometric compactness, Dirichlet and mixed bracketing, and
passage to the limit on the sections. The statement contains no strict gap. -/
def SectionBracketing (M : ℕ) : Prop :=
  ∀ (P : ℕ → Body 3 M) (k : ℕ → ℝ) (q : ℝ), (∀ j, 0 < k j) → 0 < q →
    Tendsto (fun j => (P j).aspect) atTop atTop →
    Tendsto (fun j => k j * (P j).inradius) atTop (𝓝 q) →
    ∃ (m p : ℕ) (T : Table m p) (φ : ℕ → ℕ),
      0 < m ∧ 0 < p ∧ m+p = 3 ∧ StrictMono φ ∧ T.Regular q ∧
      Tendsto (fun j => (P (φ j)).ratio (k (φ j))) atTop (𝓝 (T.profile q))

/-- No uniform strictness of the individual section inequalities is required. -/
theorem compact_band (hb : SectionBracketing M) (h₁ : SectionBound 1)
    (h₂ : SectionBound 2) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ (P : Body 3 M) (k : ℝ),
      0 < k → k * P.inradius ∈ Icc a b → B ≤ P.aspect → P.ratio k ≤ c 3 - ε := by
  by_contra! h
  have bad (j : ℕ) := h (j+1) (by positivity) (1/((j : ℝ)+1)) (by positivity)
  choose P k hk hq hasp hbad using bad
  obtain ⟨q,hq',σ,hσ,hlim⟩ := isCompact_Icc.tendsto_subseq hq
  have hp := ha.trans_le hq'.1
  have hesc : Tendsto (fun j => (P j).aspect) atTop atTop := by
    apply tendsto_atTop_mono (f := fun j : ℕ => (j : ℝ)) _ tendsto_natCast_atTop_atTop
    exact fun j => (le_add_of_nonneg_right zero_le_one).trans (hasp j)
  obtain ⟨m,p,T,φ,hm,hp',he,hφ,hreg,hr⟩ := hb (P ∘ σ) (k ∘ σ) q
    (fun j => hk _) hp (hesc.comp hσ.tendsto_atTop) hlim
  have hbound : SectionBound m := by
    rcases (show m = 1 ∨ m = 2 by omega) with h | h
    · exact h.symm ▸ h₁
    exact h.symm ▸ h₂
  have hstrict := T.profile_strict hp hm hbound hreg
  have hzero : Tendsto (fun j => 1 / ((σ (φ j) : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp (hσ.tendsto_atTop.comp hφ.tendsto_atTop)
  have hh := le_of_tendsto_of_tendsto ((tendsto_const_nhds (x := c 3)).sub hzero) hr
    (Eventually.of_forall fun j => (hbad (σ (φ j))).le)
  rw [sub_zero] at hh
  exact hstrict.not_ge hh

/-- High frequency consumes only half of the surface coefficient. -/
theorem high_frequency (hw : UniformWeyl 3 M) :
    ∃ K : ℝ, 0 < K ∧ ∀ (P : Body 3 M) (k : ℝ), 0 < k → K ≤ k * P.inradius →
      P.ratio k ≤ c 3 - (c 2 / 8) / (1 + k * P.inradius) := by
  have hc := c_pos 2
  obtain ⟨K,hK,H⟩ := hw (c 2 / 8) (by positivity)
  refine ⟨K,hK,fun P k hk hl => ?_⟩
  have hp := P.phase_pos hk
  have hr := P.radius_pos
  have he := (le_abs_self _).trans (H P k hk hl)
  unfold Body.remainder at he
  change P.N k - c 3 * P.phase k + c 2 / 4 * P.wall k ≤ _ at he
  have hwall : P.phase k / (1 + k * P.inradius) ≤ P.wall k := by
    rw [div_le_iff₀ (by positivity)]
    exact (P.phase_le_wall hk (by decide)).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left zero_le_one) (P.wall_pos hk).le)
  unfold Body.ratio
  rw [div_le_iff₀ hp, sub_mul, div_mul_eq_mul_div, mul_div_assoc]
  linarith [mul_le_mul_of_nonneg_left hwall (show 0 ≤ c 2/8 by positivity)]


/-- A uniform deficit on each compact interval of positive normalized
frequencies, once the aspect ratio is sufficiently large. -/
def Band (M : ℕ) : Prop :=
  ∀ {a : ℝ}, 0 < a → ∀ b : ℝ, ∃ B : ℝ, 0 < B ∧ ∃ ε : ℝ, 0 < ε ∧
    ∀ (P : Body 3 M) (k : ℝ), 0 < k → k * P.inradius ∈ Icc a b →
      B ≤ P.aspect → P.ratio k ≤ c 3 - ε

theorem uniformGap_of_band (hM : 4 ≤ M) (hw : UniformWeyl 3 M) (band : Band M) :
    UniformGap M := by
  have hm : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hc := c_pos 3
  have hc' := c_pos 2
  obtain ⟨K,hK,high⟩ := high_frequency hw
  let a := 1 / (4 * (M : ℝ))
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨B,hB,η,hη,mid⟩ := band ha K
  let ε := min (min (c 3) η) (c 2/8)
  have hε : 0 < ε := by unfold ε; positivity
  have hsmall : ε ≤ c 3 := (min_le_left _ _).trans (min_le_left _ _)
  have hmed : ε ≤ η := (min_le_left _ _).trans (min_le_right _ _)
  have hbig : ε ≤ c 2/8 := min_le_right _ _
  let C := max B (unitBallVol 3 * ((B+1)*K)^3 + 1)
  refine ⟨C,hB.trans_le (le_max_left _ _),ε,hε,fun P k hk h => ?_⟩
  have hr := P.radius_pos
  have hp := P.phase_pos hk
  have hden : 0 < 1 + k * P.inradius := by positivity
  have hweak : ε / (1 + k * P.inradius) ≤ ε :=
    div_le_self hε.le (le_add_of_nonneg_right (by positivity))
  suffices H : P.ratio k ≤ c 3 - ε / (1 + k * P.inradius) by
    have hh := (div_le_iff₀ hp).mp H
    rwa [sub_mul, div_mul_eq_mul_div] at hh
  by_cases hhi : K ≤ k * P.inradius
  · exact (high P k hk hhi).trans (sub_le_sub_left
      (div_le_div_of_nonneg_right hbig hden.le) _)
  by_cases hlo : k * P.inradius ≤ a
  · rw [Body.ratio,P.zero_count (by decide) hw hk hlo,zero_div]
    exact sub_nonneg.mpr (hweak.trans hsmall)
  have hlarge : B ≤ P.aspect := by
    rcases h with h | h
    · exact P.large_aspect hk (le_of_not_ge hhi) ((le_max_right _ _).trans h)
    exact (le_max_left _ _).trans h
  exact (mid P k hk ⟨le_of_not_ge hlo,le_of_not_ge hhi⟩ hlarge).trans
    (sub_le_sub_left (hweak.trans hmed) _)

/-- Theorem A1.5, second conclusion. The intermediate-frequency case only
invokes bracketing along sequences of diverging aspect ratio. -/
theorem uniformGap_of_weyl (hM : 4 ≤ M) (hw : UniformWeyl 3 M)
    (hb : SectionBracketing M) (h₁ : SectionBound 1) (h₂ : SectionBound 2) :
    UniformGap M :=
  uniformGap_of_band hM hw (fun ha => compact_band hb h₁ h₂ ha)

end Stacks.Polytope
end
