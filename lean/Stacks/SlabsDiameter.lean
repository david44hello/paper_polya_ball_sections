-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.SlabsCoordinates

@[expose] public section

noncomputable section
namespace Stacks.Slabs

open Drum MeasureTheory Filter Set Topology Stacks.Stretch
open scoped ContDiff ENNReal RealInnerProductSpace

variable {d : ℕ}

/-! A sharp isodiametric inequality for Euclidean volume, by induction on
dimension. It gives the lower comparison with the diameter convention
for Hausdorff measure, including the unit ball factor. -/

theorem pair_of_length {S : Set ℝ} {t : ℝ} (ht : 0 < t)
    (hs : t < (volume S).toReal) : ∃ a ∈ S, ∃ b ∈ S, t < a - b := by
  by_contra! hn
  have hle : Metric.ediam S ≤ ENNReal.ofReal t := by
    apply Metric.ediam_le
    intro x hx y hy
    rw [edist_dist, Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal (abs_sub_le_iff.mpr ⟨hn x hx y hy, hn y hy x hx⟩)
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top ((Real.volume_le_diam S).trans hle)
  rw [ENNReal.toReal_ofReal ht.le] at h
  exact hs.not_ge h

theorem layer_dist_sq (F : Chart d) {S : Set (Euc (d+1))} {r t : ℝ}
    (hs : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 2 * r) (ht : 0 < t)
    {x y : Euc d} (hx : t < (volume (fiber F S x)).toReal)
    (hy : t < (volume (fiber F S y)).toReal) :
    dist x y ^ 2 + t ^ 2 < (2*r)^2 := by
  obtain ⟨a,ha,b,hb,hab⟩ := pair_of_length ht hx
  obtain ⟨c,hc,e,he,hce⟩ := pair_of_length ht hy
  have h (s : ℝ) (hs' : s ∈ fiber F S x) (u : ℝ) (hu : u ∈ fiber F S y) :
      dist x y ^ 2 + (s-u)^2 ≤ (2*r)^2 := by
    rw [← join_dist_sq]
    exact pow_le_pow_left₀ dist_nonneg (hs _ hs' _ hu) 2
  by_cases h₁ : t < a - e
  · exact lt_of_lt_of_le (add_lt_add_right (pow_lt_pow_left₀ h₁ ht.le (by decide : 2 ≠ 0)) _)
      (h a ha e he)
  · have h₂ : t < c - b := by linarith
    have h₃ := pow_lt_pow_left₀ h₂ ht.le (by decide : 2 ≠ 0)
    linarith [h b hb c hc]

theorem ball_layer (F : Chart d) {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    Metric.ball 0 (Real.sqrt (r^2 - (t/2)^2)) ⊆
      {x | t < (volume (fiber F (Metric.ball 0 r) x)).toReal} := by
  intro x hx
  rw [Metric.mem_ball, dist_zero_right] at hx
  have h₁ := (Real.lt_sqrt (norm_nonneg x)).mp hx
  let u := Real.sqrt (r^2 - ‖x‖^2)
  have hu : t/2 < u := (Real.lt_sqrt (by positivity)).mpr (by linarith)
  have sub : Ioo (-u) u ⊆ fiber F (Metric.ball 0 r) x := by
    intro s hs
    have hs' := pow_lt_pow_left₀ (abs_lt.mpr hs) (abs_nonneg s) (by decide : 2 ≠ 0)
    rw [sq_abs, show u^2 = r^2 - ‖x‖^2 from Real.sq_sqrt (by nlinarith)] at hs'
    change join F (x,s) ∈ Metric.ball 0 r
    rw [Metric.mem_ball, dist_zero_right, ← sq_lt_sq₀ (norm_nonneg _) hr.le, join_norm_sq]
    linarith
  have hm := ENNReal.toReal_mono (fiber_bounded F Metric.isBounded_ball x).measure_lt_top.ne
    (measure_mono (μ := volume) sub)
  rw [Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)] at hm
  exact lt_of_lt_of_le (by linarith) hm

/-- Comparison to the ball of half the diameter. No measurability is
required of the input, as the argument applies to its closure. -/
theorem isodiametric (d : ℕ) (S : Set (Euc d)) (r : ℝ) (hr : 0 < r)
    (hs : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 2 * r) :
    volume S ≤ volume (Metric.ball (0 : Euc d) r) := by
  induction d generalizing r with
  | zero =>
    apply measure_mono
    intro x _
    rw [Subsingleton.elim x 0]
    exact Metric.mem_ball_self hr
  | succ n ih =>
    have hb : Bornology.IsBounded S :=
      Metric.isBounded_iff.mpr ⟨2*r, fun _ hx _ hy => hs _ hx _ hy⟩
    have hd : ∀ x ∈ closure S, ∀ y ∈ closure S, dist x y ≤ 2*r := by
      intro x hx y hy
      apply (Metric.dist_le_diam_of_mem hb.closure hx hy).trans
      rw [Metric.diam_closure]
      exact Metric.diam_le_of_forall_dist_le (by positivity) hs
    let F := coordinates n
    refine (measure_mono subset_closure).trans ?_
    rw [volume_layers F isClosed_closure.measurableSet hb.closure,
      volume_layers F Metric.isOpen_ball.measurableSet Metric.isBounded_ball]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    let L := {x | t < (volume (fiber F (closure S) x)).toReal}
    rcases L.eq_empty_or_nonempty with hem | ⟨x,hx⟩
    · change volume L ≤ _
      simp [hem]
    have h₁ := layer_dist_sq F hd ht hx hx
    rw [dist_self, zero_pow (by decide : 2 ≠ 0), zero_add] at h₁
    refine (ih L _ (Real.sqrt_pos.mpr (by linarith : 0 < r^2 - (t/2)^2)) ?_).trans
      (measure_mono (ball_layer F hr ht))
    intro y hy z hz
    rw [← sq_le_sq₀ dist_nonneg (by positivity), mul_pow, Real.sq_sqrt (by linarith)]
    linarith [layer_dist_sq F hd ht hy hz]

/-- The normalization factor for Hausdorff measure defined by diameter powers. -/
def factor (d : ℕ) : ℝ≥0∞ := ENNReal.ofReal (unitBallVol d / 2^d)

theorem factor_pos (d : ℕ) : 0 < factor d := by
  have hu : 0 < unitBallVol d := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  exact ENNReal.ofReal_pos.mpr (by positivity)

/-- A ball of diameter D has volume equal to the normalizing factor times D^d. -/
theorem ball_volume (hd : 0 < d) (D : ℝ) (hD : 0 ≤ D) :
    volume (Metric.ball (0 : Euc d) (D/2)) = factor d * (ENNReal.ofReal D)^d := by
  let : NeZero d := ⟨hd.ne'⟩
  rw [Measure.addHaar_ball volume _ (by positivity), finrank_euclideanSpace_fin,
    factor, unitBallVol, ENNReal.ofReal_div_of_pos (by positivity),
    ENNReal.ofReal_toReal measure_ball_lt_top.ne, div_pow,
    ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow hD]
  simp only [div_eq_mul_inv]
  ac_rfl

theorem volume_le_diameter_power (hd : 0 < d) {S : Set (Euc d)}
    (hb : Bornology.IsBounded S) :
    volume S ≤ factor d * Metric.ediam S ^ (d : ℝ) := by
  let : NeZero d := ⟨hd.ne'⟩
  rcases eq_or_ne (Metric.ediam S) 0 with h | h
  · rw [(Metric.ediam_eq_zero_iff.mp h).measure_zero]
    exact bot_le
  have hp : 0 < Metric.diam S := ENNReal.toReal_pos h hb.ediam_ne_top
  have hiso := isodiametric d S (Metric.diam S / 2) (half_pos hp) (by
    intro x hx y hy
    rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    exact Metric.dist_le_diam_of_mem hb hx hy)
  rwa [ball_volume hd _ hp.le, Metric.diam, ENNReal.ofReal_toReal hb.ediam_ne_top,
    ← ENNReal.rpow_natCast] at hiso

/-- The one-sided comparison needed for projecting a boundary. -/
theorem volume_le_hausdorff (hd : 0 < d) (S : Set (Euc d)) :
    volume S ≤ factor d * μH[(d : ℝ)] S := by
  have hp := (factor_pos d).ne'
  have hf : factor d ≠ ⊤ := ENNReal.ofReal_ne_top
  have h : (factor d)⁻¹ • (volume : Measure (Euc d)) ≤ μH[(d : ℝ)] := by
    apply Measure.le_hausdorffMeasure _ _ 1 one_pos
    intro T hT
    have hb : Bornology.IsBounded T :=
      Metric.isBounded_iff_ediam_ne_top.mpr (hT.trans_lt ENNReal.one_lt_top).ne
    rw [smul_apply, smul_eq_mul]
    refine (mul_le_mul_right (volume_le_diameter_power hd hb) _).trans_eq ?_
    rw [← mul_assoc, ENNReal.inv_mul_cancel hp hf, one_mul]
  have hS := h S
  rw [smul_apply, smul_eq_mul] at hS
  refine le_trans ?_ (mul_le_mul_right hS (factor d))
  rw [← mul_assoc, ENNReal.mul_inv_cancel hp hf, one_mul]

end Stacks.Slabs
end
