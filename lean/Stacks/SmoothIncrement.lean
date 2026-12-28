-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.SmoothTune

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.FreeWave Stacks.Edges Stacks.Patch.Spectrum
open scoped RealInnerProductSpace FourierTransform
namespace Stacks.Packets
variable {d : ℕ} {D : Set (Euc d)} {k : ℝ} (S : Patch.Spectrum D k)
    {v : Euc d → ℝ} {f : ℝ → ℝ} {a : ℝ}
open Band
variable {w : Euc d} {q s : ℝ}
open Stacks.Polytope Metric
variable {ω : Direction d} {g : ℝ → ℝ} {b : ℝ}

variable {U : ℕ → Set (Euc d)} {Q : ℕ → ℝ}
    (T : ∀ j, Patch.Spectrum (U j) (Q j)) {c : Euc d} {δ A : ℝ}

variable {η : ℕ → Euc d → ℝ}

abbrev volumeTest (U : ℕ → Set (Euc d)) (η : ℕ → Euc d → ℝ) (j : ℕ) :=
  ∫ x in U j, η j x ^ 2

theorem RegularWindow.increment (H : RegularWindow T) (hc : UnitEstimate T) (hη : TestFamily η)
    (hQ : Tendsto Q atTop atTop) (B : Edges.Band) (s : ℝ) :
    Tendsto (fun j => (countAt (T j) (η j) (Q j+s) - countAt (T j) (η j) (Q j)) /
      Q j^(d-1) - volumeTest U η j * coefficient d (B.rise s)) atTop (𝓝 0) := by
  have he := H.edges T (hc.cluster T hQ) hη hQ (B.rise_short s)
  unfold EdgeLimit at he
  have h := ((H.offset T hc hη hQ B s).sub (H.offset T hc hη hQ B 0)).add he
  simp only [sub_zero,zero_add,add_zero] at h
  refine h.congr' ?_
  filter_upwards [hQ.eventually (eventually_ge_atTop 1),
    hQ.eventually (eventually_ge_atTop (1-s))] with j hj hs
  have hi (t : ℝ) (ht : 1 ≤ t) := (valid_smooth (T j) (hη.1 j) (hη.bound j) B
    zero_lt_one (zero_lt_one.trans_le ht) (by rwa [one_mul])).1
  have h₁ := hi (Q j+s) (by linarith)
  have h₂ := hi (Q j) hj
  simp only [B.rise_eq,integral_sub h₁ h₂,volumeTest]
  ring

theorem RegularWindow.symmetric (H : RegularWindow T) (hc : UnitEstimate T)
    (hη : TestFamily η) (hQ : Tendsto Q atTop atTop) (s : ℝ) :
    Tendsto (fun j => (countAt (T j) (η j) (Q j+s) + countAt (T j) (η j) (Q j-s)
      - 2*countAt (T j) (η j) (Q j)) / Q j^(d-1)) atTop (𝓝 0) := by
  obtain ⟨B⟩ := nonempty_band
  have h := (H.increment T hc hη hQ B s).add (H.increment T hc hη hQ B (-s))
  rw [zero_add] at h
  refine h.congr' (.of_forall fun j => ?_)
  dsimp only
  rw [B.rise_coeff,← sub_eq_add_neg]
  ring

theorem RegularWindow.finite_cost (H : RegularWindow T) (hc : UnitEstimate T)
    (hη : TestFamily η) (hQ : Tendsto Q atTop atTop) (s : ℝ) :
    ∃ C : ℝ, ∀ᶠ j in atTop, |(countAt (T j) (η j) (Q j+s) -
      countAt (T j) (η j) (Q j)) / Q j^(d-1)| ≤ C := by
  obtain ⟨B⟩ := nonempty_band
  let C := volume.real (closedBall (0 : Euc d) 5)
  let t := coefficient d (B.rise s)
  refine ⟨1+C*|t|,?_⟩
  filter_upwards [Metric.tendsto_nhds.mp (H.increment T hc hη hQ B s) 1 zero_lt_one] with j hj
  rw [Real.dist_eq,sub_zero] at hj
  have he : |volumeTest U η j * t| ≤ C*|t| := by
    rw [abs_mul];exact mul_le_mul_of_nonneg_right (hη.vol U j) (abs_nonneg _)
  have hh := abs_sub_abs_le_abs_sub
    ((countAt (T j) (η j) (Q j+s)-countAt (T j) (η j) (Q j))/Q j^(d-1)) (volumeTest U η j*t)
  unfold t at *
  linarith only [hh,hj,he]

theorem RegularWindow.window_bound (H : RegularWindow T) (hc : UnitEstimate T)
    (hη : TestFamily η) (hQ : Tendsto Q atTop atTop) (L : ℝ) :
    ∃ C : ℝ, ∀ᶠ j in atTop, ∀ s : ℝ, |s| ≤ L →
      |(countAt (T j) (η j) (Q j+s) - countAt (T j) (η j) (Q j)) / Q j^(d-1)| ≤ C := by
  obtain ⟨C,hC⟩ := H.finite_cost T hc hη hQ L
  obtain ⟨K,hK⟩ := H.finite_cost T hc hη hQ (-L)
  refine ⟨max K C,?_⟩
  filter_upwards [hQ.eventually_gt_atTop 0,hC,hK] with j hj hu hl s hs
  have h (a b : ℝ) (hab : a ≤ b) :
      (countAt (T j) (η j) (Q j+a) - countAt (T j) (η j) (Q j)) / Q j^(d-1) ≤
      (countAt (T j) (η j) (Q j+b) - countAt (T j) (η j) (Q j)) / Q j^(d-1) :=
    div_le_div_of_nonneg_right (sub_le_sub
      (countAt_mono (T j) (η j) (show Q j+a ≤ Q j+b by linarith))
      (le_refl (countAt (T j) (η j) (Q j)))) (pow_pos hj _).le
  exact abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans
      ((abs_le.mp hl).1.trans (h _ _ (abs_le.mp hs).1)),
    (h _ _ (abs_le.mp hs).2).trans ((abs_le.mp hu).2.trans (le_max_right _ _))⟩

end Stacks.Packets
