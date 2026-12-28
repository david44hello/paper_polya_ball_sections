-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Stacks.Ball
public import Drum.Proofs.ProjectionCompact
public import Drum.Proofs.AxialReal
public import Stacks.PairScale
@[expose] public noncomputable section

open Drum Drum.Projection MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace FourierTransform

namespace Stacks.Pair
open Stationary
variable {n : ℕ} {S : Set (Euc n)} {u v : H n} {a : ℝ}


open Real
variable {F G : ℂ → ℂ}

def Waveform (a : ℝ) (c u : Euc n) (l : ℕ) (F : ℂ → ℂ) (S : Set (Euc n)) : Prop :=
  ∃ v : L2Euc n, Ball.SupportedH1 S v ∧ (fourierL2 n v : Euc n → ℂ) =ᵐ[volume]
    Solid.wave a c u l F

theorem Waveform.lift {c x : Euc n} {l : ℕ} (h : Waveform a c x l F S) (δ : ℂ) :
    ∃ w : H n, Supported S w ∧ ∀ᵐ ξ, low w ξ = δ • Solid.wave a c x l F ξ := by
  obtain ⟨v,hv,he⟩ := h
  obtain ⟨w,hw,hw'⟩ := scalar_lift hv δ
  refine ⟨w,hw,?_⟩
  rw [hw']
  filter_upwards [Lp.coeFn_smul δ (fourierL2 n v),he] with ξ h1 h2
  rw [h1,Pi.smul_apply,h2]

theorem ae_scale {P : Euc n → Prop} (ha : a ≠ 0) (he : ∀ᵐ ξ, P ξ) :
    ∀ᵐ p, P (a • p) := by
  rw [ae_iff] at he ⊢
  change volume ((fun p => a • p) ⁻¹' {ξ | ¬P ξ}) = 0
  rw [Measure.addHaar_preimage_smul _ ha,he,mul_zero]

def probe (a : ℝ) (c x : Euc n) (δ : ℂ) (l : ℕ)
    (V Z : Euc n → ℂ) (F G : ℂ → ℂ) (p : Euc n) :=
  ⟪x,p⟫^l * scalar ‖p‖ (row a c δ V p) (row a c δ Z p/a)
    (F (‖p‖^2 : ℂ)).re (G (‖p‖^2 : ℂ)).re

theorem probe_zero {hs : MeasurableSet S} (h : Stationary hs a u)
    {c x : Euc n} {l : ℕ} (δ : ℂ)
    (hf : ∀ r : ℝ, (F r).im = 0) (hg : ∀ r : ℝ, (G r).im = 0)
    (hF : Waveform a c x l F S) (hG : Waveform a c x l G S)
    {V Z : Euc n → ℂ} (hv : (low u : Euc n → ℂ) =ᵐ[volume] V)
    (hz : (fourierL2 n (output hs a u) : Euc n → ℂ) =ᵐ[volume] Z) :
    Integrable (probe a c x δ l V Z F G) ∧ (∫ p, probe a c x δ l V Z F G p) = 0 := by
  obtain ⟨w,hw,hw'⟩ := hF.lift δ
  obtain ⟨y,hy,hy'⟩ := hG.lift ((a:ℂ)*δ)
  let b := a/(2*π)
  have ha := h.1
  have hb : 0 < b := by unfold b; positivity
  let f := fun ξ => value a ((2*π) • ξ) (low u ξ) (fourierL2 n (output hs a u) ξ)
    (low w ξ) (low y ξ)
  have hf' : Integrable f ∧ (∫ ξ, f ξ) = 0 := frequency h hw hy
  have he : (fun p => (a^2)⁻¹ * f (b • p)) =ᵐ[volume] probe a c x δ l V Z F G := by
    filter_upwards [ae_scale hb.ne' hw',ae_scale hb.ne' hy',ae_scale hb.ne' hv,ae_scale hb.ne' hz]
      with p hp hq hr ht
    dsimp only [f]
    rw [hp,hq,hr,ht]
    exact (congrArg ((a^2)⁻¹ * ·) (scaled_value ha c x p l hf hg δ V Z)).trans
      (inv_mul_cancel_left₀ (sq_pos_of_pos ha).ne' _)
  refine ⟨((hf'.1.comp_smul hb.ne').const_mul _).congr he,?_⟩
  rw [← integral_congr_ae he,integral_const_mul,Measure.integral_comp_smul volume f b,
    hf'.2,smul_zero,mul_zero]

end Stacks.Pair
