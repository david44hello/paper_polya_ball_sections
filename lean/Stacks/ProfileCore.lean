-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.Ball
public import Stacks.LocalFinish
public import Stacks.Sobolev
public import Stacks.StationaryReduction

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped Convolution ContDiff
namespace Stacks.Ball
open Stationary RadialVariationalModel

/-- The stationary distributional equation has no nonzero solution
of the required regularity, in either parity. -/
theorem vanish {m : ℕ} (hm : 1 ≤ m) {R : ℝ} (hr : 0 < R)
    {f : ℝ → ℝ} (hs : Even.Supported R f) (hf : Integrable f) (hreg : Regular m f)
    (he : ∀ η, Even.Test R η → kernelPairing ((m:ℝ)/2-1) (lineConv f η) = 0) :
    ∀ᵐ x, f x = 0 := by
  by_cases h : m % 2 = 0
  · let n := m / 2 - 1
    have hd : m = 2*n+2 := by dsimp [n]; omega
    obtain ⟨b,hb,hw⟩ := hreg.1 n hd
    rw [show (m:ℝ)/2 - 1 = (n:ℝ) by rw [hd]; push_cast; ring] at he
    exact even_rigidity hr hf hs hb hw he
  let L := m/2
  have hd : m = 2*L+1 := by dsimp [L]; omega
  rw [show (m:ℝ)/2 - 1 = (L:ℝ)-1/2 by rw [hd]; push_cast; ring] at he
  by_cases hl : L = 0
  · simp only [hl,Nat.cast_zero,zero_sub,← neg_div] at he
    exact Causal.order_zero hr hf hs he
  have hl' : 1 ≤ L := by omega
  obtain ⟨u,hu,hc,hsupp,c,hrep⟩ := Local.inversion L hl' R hr f hs hf (hreg.2 L hd)
    (Causal.equation hr hf hs L he)
  have hh := (Odd.trace_rigidity hl' (by positivity) hc hrep hsupp).2
  have hzero : u =ᵐ[volume.restrict (Ioo 0 (2*R))] 0 :=
    (ae_restrict_mem measurableSet_Ioo).mono fun _ h => hh h
  have hglobal := (ae_restrict_iff' measurableSet_Ioo).mp hzero
  have ht : MeasurePreserving (fun x : ℝ => x+R) volume volume :=
    measurePreserving_add_right volume R
  apply hs.global_zero
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hu, ht.quasiMeasurePreserving.ae hglobal] with x hx hx' hxI
  rw [hx]
  exact hx' (show x+R ∈ Ioo 0 (2*R) from ⟨by linarith [hxI.1], by linarith [hxI.2]⟩)

/-- The integrand of the polarized two-profile energy with an interior
variation. Its integral is the real spectral variation. -/
def integrand (m : ℕ) (F G : ℂ → ℂ) (η : ℝ → ℝ) (ξ : Euc m) :=
  (‖ξ‖ ^ 2 - 1) *
    (F (‖ξ‖ ^ 2 : ℂ) * starRingEnd ℂ (variationF η (‖ξ‖ ^ 2 : ℂ))).re +
    hemisphereSymbol 1 ξ *
      ((F (‖ξ‖ ^ 2 : ℂ) * starRingEnd ℂ (variationG η (‖ξ‖ ^ 2 : ℂ))).re +
       (variationF η (‖ξ‖ ^ 2 : ℂ) * starRingEnd ℂ (G (‖ξ‖ ^ 2 : ℂ))).re) -
    (G (‖ξ‖ ^ 2 : ℂ) * starRingEnd ℂ (variationG η (‖ξ‖ ^ 2 : ℂ))).re

end Stacks.Ball
