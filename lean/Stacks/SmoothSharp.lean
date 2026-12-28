-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.SmoothEdges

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

theorem valid_smooth (hv : v ∈ testFunctions univ) (hh : ∀ x, v x^2 ≤ 1)
    (B : Edges.Band) (hb : 0 < b) (hq : 0 < q) (hl : 1 ≤ b*q) :
    B.K.Valid b q (S.frequencies v 1) := by
  have h {m : ℝ → ℝ} (ht : Edges.Test m (B.R*b)) (hr : Rapid m) :
      Integrable m (S.frequencies v 1) :=
    S.spectral_integrable hv.1.continuous hh
      (LocalCount.summable_mode S zero_lt_one (ht.decay hr)) ht.even
  exact ⟨h (B.smooth_test hq.le hb) (B.rapid_smooth hq hb hl),
    h (B.envelope_test hb q) (B.rapid_envelope hq hb hl)⟩

def shortSum (B : Edges.Band) (b : ℝ) (v : Euc d → ℝ) :=
  ∫ s, B.K.smooth b k s ∂S.frequencies v 1

theorem RegularWindow.sharp (H : RegularWindow T) (hc : Cluster T)
    (hη : TestFamily η) (hQ : Tendsto Q atTop atTop) (B : Edges.Band) (hb : 0 < b) :
    Tendsto (fun j => ((∫ x in U j, η j x ^ 2 * (T j).ρ x) -
      shortSum (T j) B b (η j)) / Q j^(d-1)) atTop (𝓝 0) := by
  let μ j := (T j).frequencies (η j) 1
  have hi : ∀ t : ℝ, b ≤ t → ∀ᶠ j in atTop, B.K.Valid t (Q j) (μ j) := by
    intro t ht
    have hp := hb.trans_le ht
    filter_upwards [hQ.eventually_gt_atTop 0,(hQ.const_mul_atTop hp).eventually
      (eventually_ge_atTop 1)] with j hj hl
    exact valid_smooth (T j) (hη.1 j) (hη.bound j) B hp hj hl
  have h := B.close hQ hb (.of_forall (hη.vol U)) hi (fun t ht =>
    ⟨H.edges T hc hη hQ (short_tail B hb ht),H.edges T hc hη hQ (short_guard B (hb.trans_le ht))⟩)
  refine h.congr' ?_
  filter_upwards [hQ.eventually_gt_atTop 0] with j hj
  have he := (T j).frequency_trace (η j) hj.le zero_lt_one (hη.1 j).1.continuous (hη.bound j)
  rw [mul_one,← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U j)
    (fun x hx => by rw [(T j).off x hx,mul_zero])] at he
  dsimp only [μ,shortSum]
  rw [he]

end Stacks.Packets
