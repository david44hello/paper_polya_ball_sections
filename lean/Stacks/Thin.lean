-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.Cheeger
public import Stacks.HalfScale
public import Stacks.Regroup

@[expose] public noncomputable section
open Drum Set MeasureTheory Real
open scoped ENNReal ContDiff InnerProductSpace
namespace Stacks.Domain

/-- Distributional perimeter, with no finiteness convention at infinity. -/
def perimeter {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] (S : Set F) : ℝ≥0∞ :=
  ⨆ g : F → F, ⨆ (_ : ContDiff ℝ (1 : WithTop ℕ∞) g), ⨆ (_ : HasCompactSupport g),
    ⨆ (_ : ∀ z, ‖g z‖ ≤ 1), ENNReal.ofReal
      (∫ z in S, LinearMap.trace ℝ F (fderiv ℝ g z).toLinearMap)

/-- The paper's integral of perpendicular section perimeters. -/
def sectionPerimeter (B : Domain) (e : Euc B.dim) : ℝ≥0∞ :=
  ∫⁻ t : ℝ, perimeter {z : (ℝ ∙ e)ᗮ | (z : Euc B.dim) + t • e ∈ B.carrier}

def iso (A : Domain) : ℝ :=
  A.dim * (unitBallVol A.dim / A.size) ^ (1 / (A.dim : ℝ))

/-- The L¹ Sobolev inequality with Euclidean isoperimetric constant
applied to smooth tests on a set of finite volume. -/
def Isoperimetric : Prop := ∀ A : Domain, A.iso ≤ A.cheeger

/-- Numerical coefficient obtained from the length moment in (B5.1).
Both dimension regimes must be checked because the q = 2 moment is different. -/
theorem axis_coefficient {d q x a : ℝ}
    (hx : x ≤ 1) (hd : q + 1 ≤ d)
    (hm : (q = 2 ∧ a^2 ≤ 610) ∨ (3 ≤ q ∧ a^2 ≤ 691)) :
    (1/2:ℝ) * √(q/(q-1)) * a * (d/(d-x)) ≤ 28 := by
  have hq : 2 ≤ q := by rcases hm with ⟨h,_⟩ | ⟨h,_⟩ <;> linarith
  have hpos : 0 < d-x := by linarith
  have hrat : 0 ≤ d/(d-x) := div_nonneg (by linarith) hpos.le
  have hs := Real.sq_sqrt (show 0 ≤ q/(q-1) from div_nonneg (by linarith) (by linarith))
  rcases hm with ⟨rfl,ha⟩ | ⟨hq',ha⟩
  · have h : d/(d-x) ≤ 3/2 := (div_le_iff₀ hpos).mpr (by linarith)
    have hg : √((2:ℝ)/(2-1))*a ≤ 35 := by
      have hz := congrArg (fun t => t * a^2) hs
      nlinarith only [ha, hz, sq_nonneg (√((2:ℝ)/(2-1))*a - 35)]
    linarith [mul_le_mul_of_nonneg_right hg hrat]
  · have h : d/(d-x) ≤ 4/3 := (div_le_iff₀ hpos).mpr (by linarith)
    have hu : q / (q-1) ≤ 3/2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    have hg : √(q/(q-1))*a ≤ 33 := by
      have hz := congrArg (fun t => t * a^2) hs
      nlinarith only [ha, hz, mul_le_mul_of_nonneg_right hu (sq_nonneg a),
        sq_nonneg (√(q/(q-1))*a - 33)]
    linarith [mul_le_mul_of_nonneg_right hg hrat]

/-- Fixed-axis integral estimate before the final moment and Cheeger steps
of Section B8. The premises identify the same axis at all scales. -/
def AxisEstimate : Prop :=
  ∀ {U A B : Domain}, U.Splits A B → 2 ≤ B.dim →
  ∀ e : Euc B.dim, ‖e‖ = 1 → B.sectionPerimeter e ≠ ⊤ → ∀ k : ℝ, 0 < k →
  ∃ a : ℝ, ((B.dim = 2 ∧ a^2 ≤ 610) ∨ (3 ≤ B.dim ∧ a^2 ≤ 691)) ∧
  let s := U.time k
  let x := A.fraction s
  let d := (U.dim : ℝ)
  let q := (B.dim : ℝ)
  1 - U.relative k ≤ 1 - x +
    (1/2:ℝ) * √(q/(q-1)) * a * ((1-x)*d/(d-x)) * √s *
      (B.sectionPerimeter e).toReal / B.size

variable {A B U : Domain} {k : ℝ}

/-- The thin-product implication in Theorem B1.3, reduced to the unrounded
fixed-direction estimate. -/
theorem thin_axis (axis : AxisEstimate) (hs : U.Splits A B) (hq : 2 ≤ B.dim)
    {e : Euc B.dim} (he : ‖e‖ = 1) (hf : B.sectionPerimeter e ≠ ⊤)
    (h : 32 * (B.sectionPerimeter e).toReal / B.size ≤ A.cheeger) (hk : 0 < k) :
    B.size/8 * A.loss (U.time k) ≤ U.deficit k ∧ 0 < B.size/8 * A.loss (U.time k) := by
  have hA := A.size_pos
  have hB := B.size_pos
  have ht := U.time_pos hk
  have hx0 := A.loss_positive ht
  refine ⟨?_, by positivity⟩
  obtain ⟨a, ha, hbound⟩ := axis hs hq e he hf k hk
  let s := U.time k
  let x := A.fraction s
  let P := (B.sectionPerimeter e).toReal
  let d := (U.dim : ℝ)
  let q := (B.dim : ℝ)
  have hx : x ≤ 1 := (div_le_one hA).mpr (A.loss_bounds ht.le).2
  have hd : q + 1 ≤ d := by
    dsimp [q,d]
    exact_mod_cast (show B.dim + 1 ≤ U.dim by have := A.hd; have := hs.1; omega)
  have hc := axis_coefficient (a := a) hx hd (by
    rcases ha with ⟨h2,h2'⟩ | ⟨h3,h3'⟩
    · exact .inl ⟨by dsimp [q]; exact_mod_cast h2, h2'⟩
    · exact .inr ⟨by dsimp [q]; exact_mod_cast h3, h3'⟩)
  have hcheeg : √s * A.cheeger * (1-x) ≤ x := by
    have hh := A.cheeger_loss ht
    change √s * A.cheeger * (A.size - A.loss s) ≤ A.loss s at hh
    dsimp [x,fraction]
    field_simp
    linarith only [hh]
  have hmain : x/8 ≤ U.relative k := by
    have hnn : 0 ≤ (1-x) * √s * P / B.size :=
      div_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hx)
        (sqrt_nonneg _)) ENNReal.toReal_nonneg) hB.le
    have haxis := mul_le_mul_of_nonneg_right hc hnn
    have hcut := mul_le_mul_of_nonneg_right h (mul_nonneg (sqrt_nonneg s) (sub_nonneg.mpr hx))
    change 32 * P / B.size * _ ≤ _ at hcut
    change 1 - U.relative k ≤ 1 - x + 1/2 * √(q/(q-1)) * a *
      ((1-x)*d/(d-x)) * √s * P / B.size at hbound
    simp only [div_eq_mul_inv] at haxis hcut hbound
    linarith only [haxis, hcut, hbound, hcheeg]
  have hm := (le_div_iff₀ U.size_pos).mp hmain
  rw [Regroup.splits_size hs] at hm
  apply le_trans _ hm
  dsimp [x,s,fraction]
  field_simp
  linarith

theorem iso_dilate (A : Domain) {a : ℝ} (ha : 0 < a) :
    (Half.dilated A ha).iso = A.iso / a := by
  have hd : (0:ℝ) < A.dim := by exact_mod_cast A.hd
  have hw : 0 < unitBallVol A.dim := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  have hA := A.size_pos
  have he : (Half.dilated A ha).size = a ^ A.dim * A.size :=
    vol_dilateSet ha A.carrier
  unfold iso
  rw [he]
  change (A.dim:ℝ) * (unitBallVol A.dim / (a ^ A.dim * A.size)) ^ (1 / (A.dim:ℝ)) = _
  rw [mul_comm (a ^ A.dim), ← div_div, Real.div_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast_mul ha.le, mul_one_div_cancel hd.ne', Real.rpow_one, mul_div_assoc]

/-- Theorem B1.3, both the Cheeger test and its explicit scale consequence,
given the fixed-axis Fourier bound and Euclidean isoperimetry. The section
perimeter is an extended real, so its finiteness is explicit. -/
theorem theorem_B1_3 (axis : AxisEstimate) (isop : Isoperimetric)
    (A B : Domain) (hq : 2 ≤ B.dim) (e : Euc B.dim) (he : ‖e‖ = 1)
    (hf : B.sectionPerimeter e ≠ ⊤) :
    let P := (B.sectionPerimeter e).toReal
    (32 * P / B.size ≤ A.cheeger →
      ∀ U : Domain, U.Splits A B → ∀ k : ℝ, 0 < k →
        B.size/8 * A.loss (U.time k) ≤ U.deficit k ∧ 0 < B.size/8 * A.loss (U.time k)) ∧
    (∀ (a : ℝ) (ha : 0 < a), a ≤ A.iso * B.size / (32 * P) →
      ∀ U : Domain, U.Splits (Half.dilated A ha) B → ∀ k : ℝ, 0 < k →
        B.size/8 * (Half.dilated A ha).loss (U.time k) ≤ U.deficit k ∧
          0 < B.size/8 * (Half.dilated A ha).loss (U.time k)) := by
  intro P
  refine ⟨fun h _ hs _ hk => thin_axis axis hs hq he hf h hk, ?_⟩
  intro a ha hscale U hs k hk
  refine thin_axis axis hs hq he hf (le_trans ?_ (isop _)) hk
  rw [iso_dilate, div_le_div_iff₀ B.size_pos ha]
  have hp : 0 < P := by
    by_contra! hn
    have hz : P = 0 := le_antisymm hn ENNReal.toReal_nonneg
    rw [hz, mul_zero, div_zero] at hscale
    exact ha.not_ge hscale
  rw [le_div_iff₀ (by positivity)] at hscale
  exact (mul_comm _ _).le.trans hscale

end Stacks.Domain
