-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.MicroTimeBound
public import Stacks.MicroBilliard

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Metric
open scoped ContDiff RealInnerProductSpace FourierTransform
namespace Stacks.Micro
variable {d : ℕ} {ψ : ℝ → ℝ} {A C δ l τ : ℝ}

variable {E : Set (Euc d)} {r : ℝ}

/-- The data producing a finite cosine sum, including its forcing. -/
structure Expansion (E : Set (Euc d)) (r A C : ℝ) where
  I : Finset ℕ
  L : ℕ → ℝ
  u : ℕ → Euc d → ℝ
  z : ℕ → Euc d → ℝ
  f : ℕ → Euc d → ℝ
  h : ℕ → Euc d → ℝ
  band : ∀ i ∈ I, L i ∈ Icc (A/2) (2*A)
  realPart : Component E r A C I L u f
  imagPart : Component E r A C I L z h

namespace Expansion
variable (W : Expansion E r A C)

def fieldAt (t : ℝ) :=
  pair (oscillate W.I W.L W.u t) (oscillate W.I W.L W.z t)

def combined (c : ℕ → ℝ) :=
  filteredSize W.I W.L W.u W.f A c + filteredSize W.I W.L W.z W.h A c

/-- The factor A includes the time Fourier Jacobian. Squared normal
data are scaled by A⁻². Both signs of the cosine are retained. -/
def temporalMajorant (ψ : ℝ → ℝ) (τ : ℝ) :=
  (W.combined (fun i => (toneFT ψ A (W.L i) τ).re) +
    W.combined (fun i => (toneFT ψ A (W.L i) τ).im)) / A

private theorem positive (c : ℕ → ℝ) : 0 ≤ W.combined c := by
  have h (u : ℕ → Euc d → ℝ) (b : ℕ → ℝ) : 0 ≤ sumPower W.I b u :=
    integral_nonneg fun _ => sq_nonneg _
  unfold combined filteredSize
  exact add_nonneg (add_nonneg (add_nonneg (mul_nonneg (sq_nonneg A) (h _ _)) (h _ _)) (h _ _))
    (add_nonneg (add_nonneg (mul_nonneg (sq_nonneg A) (h _ _)) (h _ _)) (h _ _))

theorem time_bound (hC : 0 ≤ C) (hA : 1 ≤ A) {M : ℝ} (hM : 0 < M)
    (ht : ∀ l ∈ Icc (A/2) (2*A), A^2 * ‖toneFT ψ A l τ‖ ≤ M) :
    ‖W.temporalMajorant ψ τ‖ ≤ 72*C*M^2 / A := by
  have hp := W.realPart.uniform_time hC hA W.band hM ht
  have hq := W.imagPart.uniform_time hC hA W.band hM ht
  rw [temporalMajorant,Real.norm_of_nonneg
    (div_nonneg (add_nonneg (W.positive _) (W.positive _)) (by positivity))]
  apply div_le_div_of_nonneg_right _ (by positivity : 0 ≤ A)
  unfold combined
  linarith only [hp.1,hp.2,hq.1,hq.2]

end Expansion

theorem expansion {g : ℝ → Euc d → ℂ} (h : Forced E r A C g) :
    ∃ W : Expansion E r A C, g = W.fieldAt := by
  obtain ⟨I,L,u,z,f,h,hL,hu,hz,he⟩ := h
  exact ⟨⟨I,L,u,z,f,h,hL,hu,hz⟩,funext he⟩

def ThinTime (P : ℕ → (ℝ → ℝ) → ℝ → ℝ) :=
  ∀ ψ : ℝ → ℝ, Weight ψ → ∀ τ : ℝ, |τ| ∉ Icc (1/2:ℝ) 2 →
    ∃ δ : ℝ, 0 < δ ∧ Tendsto (fun j => ∫ s in ball τ δ, P j ψ s) atTop (𝓝 0)

theorem thin_time {D : ℕ → Set (Euc d)} {A : ℕ → ℝ} {P : ℕ → (ℝ → ℝ) → ℝ → ℝ}
    (hC : 0 ≤ C) (ha : Tendsto A atTop atTop)
    (he : ∀ᶠ j in atTop, ∃ W : Expansion (D j) r (A j) C, P j = W.temporalMajorant) :
    ThinTime P := by
  intro ψ hψ τ ht
  obtain ⟨δ,hδ,hs⟩ := time_margin ht
  obtain ⟨M,hM,hm⟩ := tone_decay hψ hδ
  have hh : Tendsto (fun j => 72*C*M^2 / A j) atTop (𝓝 0) := tendsto_const_nhds.div_atTop ha
  have hu := hh.const_mul (volume.real (ball τ δ))
  rw [mul_zero] at hu
  refine ⟨δ,hδ,squeeze_zero_norm' ?_ hu⟩
  filter_upwards [ha.eventually_ge_atTop 1,he] with j hj h
  obtain ⟨W,hW⟩ := h
  rw [hW]
  have hi : IntegrableOn (fun _ => 72*C*M^2 / A j) (ball τ δ) :=
    integrableOn_const isBounded_ball.measure_lt_top.ne
  refine (norm_integral_le_of_norm_le hi ?_).trans_eq (by rw [setIntegral_const,smul_eq_mul])
  filter_upwards [ae_restrict_mem measurableSet_ball] with s hs'
  exact W.time_bound hC hj hM (fun l hl => hm _ _ _ (zero_lt_one.trans_le hj) hl (hs _ hs'))

end Stacks.Micro
