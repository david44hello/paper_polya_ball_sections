-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.MicroCropInitial

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Packets Stacks.FreeWave Metric
open scoped ContDiff RealInnerProductSpace FourierTransform
namespace Stacks.Micro
variable {d : ℕ} {D : Set (Euc d)} {k : ℝ} (S : Patch.Spectrum D k)
    {v : Euc d → ℝ} {w : Euc d} {A : ℝ}

open Stacks.Short Stacks.Polytope Stacks.Billiard
variable {U : ℕ → Set (Euc d)} {q R : ℕ → ℝ}
    (T : ∀ j, Patch.Spectrum (U j) (q j))

variable {E K : Set (Euc d)} {r a b : ℝ}

variable {ψ : ℕ → ℕ} {Z : Front d}
    (A : Identifies U E (r+4)) (B : Screen d r)

theorem NearZero.comp {f : ℕ → ℝ → ℝ} (h : NearZero f) (hψ : StrictMono ψ) :
    NearZero (f ∘ ψ) := by
  obtain ⟨a,ha,b,hb,he⟩ := h
  exact ⟨a,ha,b ∘ ψ,hb.comp hψ.tendsto_atTop,hψ.tendsto_atTop.eventually he⟩

theorem Detects.origin {g : ℕ → ℝ → Euc d → ℂ} (h : Detects g R Z)
    (hd : 1 ≤ d) (hv : v ∈ testFunctions D)
    (hr : Tendsto R atTop atTop)
    (h0 : NearZero (fun j t => ∫ z, ‖full v (R j • w) t z - g j t z‖^2))
    (hg : ∀ᶠ j in atTop, ∀ t, Integrable (g j t) ∧ MemLp (g j t) 2)
    {x p : Euc d} (hz : (0,x,p) ∈ Z) :
    x ∈ tsupport v ∧ p = w := by
  constructor
  · by_contra hn
    obtain ⟨δ,hδ,hs⟩ := local_position hd hv h0 hg hn
    exact h.space _ _ hz δ hδ hs
  by_contra hn
  obtain ⟨δ,hδ,hs⟩ := local_momentum hd hv h0 hg hr hn
  exact h.freq _ _ hz δ hδ hs

theorem crop_dissipates {g : ℕ → ℝ → Euc d → ℂ}
    (hψ : StrictMono ψ) (hv : tsupport v ⊆ ball 0 (r+2))
    (he : ∀ᶠ j in atTop, ∀ x ∈ tsupport v, A.e j x = x)
    (h : dissipates ((crop A B g) ∘ ψ) (R ∘ ψ) v w a b) :
    dissipates (g ∘ ψ) (R ∘ ψ) v w a b := by
  obtain ⟨δ,hδ,ht⟩ := h
  refine ⟨δ,hδ,ht.congr' ?_ EventuallyEq.rfl⟩
  filter_upwards [hψ.tendsto_atTop.eventually he] with j hj
  refine .of_forall fun t => ?_
  simp only [scan,Function.comp_def,crop_scan A B v g hj hv t]

end Stacks.Micro
