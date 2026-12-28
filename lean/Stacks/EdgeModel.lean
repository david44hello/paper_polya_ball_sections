-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.EdgeSplit

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum
open scoped ENNReal
namespace Stacks.Edges

variable {d : ℕ} {k : ℝ} {H : Euc d → ℝ}

/-- Symmetric image in frequency of a nonnegative phase weight. -/
def radial (H : Euc d → ℝ) : Measure ℝ :=
  let μ := volume.withDensity (fun ξ => ENNReal.ofReal (H ξ))
  (2 : ℝ≥0∞)⁻¹ • μ.map (fun ξ => ‖ξ‖) +
    (2 : ℝ≥0∞)⁻¹ • μ.map (fun ξ => -‖ξ‖)

theorem radial_count (hc : Continuous H) (hp : ∀ ξ, 0 ≤ H ξ) (hk : 0 < k) :
    radial H (Icc (-k) k) = ENNReal.ofReal (∫ ξ in Metric.closedBall 0 k, H ξ) := by
  have h₁ : (fun ξ : Euc d => ‖ξ‖) ⁻¹' Icc (-k) k = Metric.closedBall 0 k := by
    ext ξ
    simp [show -k ≤ ‖ξ‖ from by linarith [norm_nonneg ξ]]
  have h₂ : (fun ξ : Euc d => -‖ξ‖) ⁻¹' Icc (-k) k = Metric.closedBall 0 k := by
    ext ξ
    simp [show -‖ξ‖ ≤ k from by linarith [norm_nonneg ξ]]
  have hi : IntegrableOn H (Metric.closedBall 0 k) :=
    hc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  simp only [radial,add_apply,smul_apply,Measure.map_apply measurable_norm measurableSet_Icc,
    Measure.map_apply (show Measurable (fun ξ : Euc d => -‖ξ‖) from measurable_norm.neg) measurableSet_Icc,h₁,h₂,smul_eq_mul,
    withDensity_apply _ measurableSet_closedBall,
    ofReal_integral_eq_lintegral_ofReal hi (.of_forall hp)]
  rw [mul_comm,← div_eq_mul_inv,ENNReal.add_halves]

theorem radial_value (hc : Continuous H) (hp : ∀ ξ, 0 ≤ H ξ) (hk : 0 < k) :
    (radial H).real (Icc (-k) k) = ∫ ξ in Metric.closedBall 0 k, H ξ := by
  rw [measureReal_def,radial_count hc hp hk,ENNReal.toReal_ofReal (integral_nonneg hp)]

variable {n : ℕ} {B : Band} {q : ℕ → ℝ} {b T C α : ℝ}

def MatchedPair (μ ν : ℕ → Measure ℝ) (B : Band) (n : ℕ) (q : ℕ → ℝ) (T b C α : ℝ) :=
  ∃ (G : Piece B n q T C) (F : Piece B n q b α),
    ∀ᶠ j in atTop, G.actual j + F.actual j = μ j ∧
      density (G.w j) + density (F.w j) = ν j

def Compare (μ ν : ℕ → Measure ℝ) (n : ℕ) (q : ℕ → ℝ) :=
  ∃ (B : Band) (b C : ℝ), 0 < b ∧ 0 < C ∧ ∀ T : ℝ, 1+b < T →
    ∀ α : ℝ, 0 < α → MatchedPair μ ν B n q T b C α

theorem compare_limit {μ ν : ℕ → Measure ℝ} (hq : Tendsto q atTop atTop)
    (hμ : ∀ j, μ j (Icc (-(q j)) (q j)) ≠ ⊤)
    (hν : ∀ j, ν j (Icc (-(q j)) (q j)) ≠ ⊤)
    (h : Compare μ ν n q) : Tendsto (fun j =>
      ((μ j).real (Icc (-(q j)) (q j)) - (ν j).real (Icc (-(q j)) (q j))) /
        (q j)^n) atTop (𝓝 0) := by
  obtain ⟨B,b,C,hb,hc,H⟩ := h
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let M := 4 * B.weight (n+1)
  have hm : 0 ≤ M := mul_nonneg (by norm_num) (B.weight_nonneg _)
  let δ := (ε/4)/(M+1)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨T,hT⟩ := exists_gt (max (1+b) (C/δ))
  obtain ⟨hl,hr⟩ := max_lt_iff.mp hT
  have ht : 0 < T := by linarith
  have ha := mul_pos hb hd
  obtain ⟨G,F,hgf⟩ := H T hl _ ha
  filter_upwards [hgf,G.estimate hq ht hc (show 0 < ε/4 by positivity),
    F.estimate hq hb ha (show 0 < ε/4 by positivity)] with j hj hg hf
  have h₁ := hμ j
  have h₂ := hν j
  rw [← hj.1] at h₁
  rw [← hj.2] at h₂
  rw [Real.dist_eq,sub_zero,← hj.1,← hj.2,← on_interval h₁,← on_interval h₂,
    show ∀ a b c d : ℝ, a+b-(c+d)=a-c+(b-d) by intros;ring,add_div]
  refine (abs_add_le _ _).trans_lt ((add_le_add hg hf).trans_lt ?_)
  have hsmall : C/T ≤ δ := (div_le_iff₀ ht).mpr (by
    rw [mul_comm]; exact ((div_lt_iff₀ hd).mp hr).le)
  rw [mul_div_cancel_left₀ _ hb.ne']
  have hh : δ * (M+1) = ε/4 := div_mul_cancel₀ _ (by positivity : (M+1) ≠ 0)
  change M * _ + _ + (M * _ + _) < _
  linarith only [hh,hd,mul_le_mul_of_nonneg_left hsmall hm]

end Stacks.Edges
