-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.MicroHermitian

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Packets Stacks.Billiard Metric
open scoped ContDiff RealInnerProductSpace FourierTransform
namespace Stacks.Micro
variable {d : ℕ} {E : Set (Euc d)} {r C : ℝ}
    {A R : ℕ → ℝ} {μ : Measure (Phase d)} {ν : Measure (Impact d)}
    {P Q : ℕ → (ℝ → ℝ) → ℝ → ℝ}
    {F : MovingFrame d} {g q : ℕ → ℝ → Euc d → ℂ} {φ : ℕ → ℕ}

open scoped ComplexConjugate

def principalTest (f : Phase d → ℝ) (z : Phase d) := f z * symbol z

theorem Hermitian.principal {mix : (Phase d → ℝ) → ℝ}
    (h : Hermitian E R g q μ mix) {f : Phase d → ℝ} (hd : ContDiff ℝ ∞ f)
    (hf : HasCompactSupport f) {χ : Base d → ℝ} (hc : Cutoff f χ) :
    Tendsto (fun j => (pairing (R j) (principalTest f) (localizeField χ (g j)) (g j)).re)
      atTop (𝓝 (∫ z, f z * symbol z ∂μ)) := by
  have hs : ContDiff ℝ ∞ (symbol (d := d)) :=
    ((contDiff_fst.snd.snd).norm_sq ℝ).sub (contDiff_snd.pow 2)
  have hu : Cutoff (principalTest f) χ :=
    ⟨hc.1,fun z hz => hc.2 _ (tsupport_mul_subset_left hz)⟩
  have ht := (h (principalTest f) (hd.mul hs) hf.mul_right χ hu).1
  rw [integral_complex_ofReal] at ht
  exact Complex.continuous_re.continuousAt.tendsto.comp ht

def volumePair (E : Set (Euc d)) (l : ℝ) (f : Phase d → ℝ) (χ : Base d → ℝ)
    (u q : ℝ → Euc d → ℂ) :=
  (pairing l f (localizeField χ (fun t => E.indicator (q t))) u).re

/-- Surface delta contribution in fixed coordinates with the scaled
trace as input. The limiting metric is Euclidean. -/
def wallPair (E : Set (Euc d)) (l : ℝ) (f : Phase d → ℝ) (χ : Base d → ℝ)
    (u w : ℝ → Euc d → ℂ) :=
  unitBallVol (d-1) / 2^(d-1) *
    (∫ x : Base d, (∫ t : ℝ, ∫ y, opKernel l f x (t,y) * (χ (t,y):ℂ) *
        (w t y / ((2*π*l:ℝ):ℂ)) ∂boundaryArea E) * conj (u x.1 x.2)).re

def jumpTerm (E : Set (Euc d)) (l : ℝ) (f : Phase d → ℝ) (χ : Base d → ℝ)
    (u q w : ℝ → Euc d → ℂ) :=
  -volumePair E l f χ u q / (2*π*l)^2 - wallPair E l f χ u w / (2*π*l)

/-- The principal-symbol calculation for the extended wave, using
the forced jump identity. The estimates are the L² operator and
H^(−3/4) to L² bounds on the compact test. -/
def JumpFormula (E : Set (Euc d)) (F : MovingFrame d) (R : ℕ → ℝ)
    (g q w : ℕ → ℝ → Euc d → ℂ) (φ : ℕ → ℕ) :=
  ∀ f : Phase d → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
    ∃ (χ : Base d → ℝ) (M : ℝ), Cutoff f χ ∧ 0 ≤ M ∧
      (∀ᶠ j in atTop, let i := φ j
        (∀ B : ℝ, 0 ≤ B → SourceBound (q i) B →
          ‖volumePair E (R i) f χ (pull F g i) (pull F q i)‖ ≤ M*B) ∧
        ‖wallPair E (R i) f χ (pull F g i) (pull F w i)‖ ≤ M * (2*π*R i) ^ (3/4:ℝ)) ∧
      Tendsto (fun j => let i := φ j
        (pairing (R i) (principalTest f) (localizeField χ (pull F g i)) (pull F g i)).re -
          jumpTerm E (R i) f χ (pull F g i) (pull F q i) (pull F w i)) atTop (𝓝 0)

theorem JumpFormula.principal {mix : (Phase d → ℝ) → ℝ} {w : ℕ → ℝ → Euc d → ℂ}
    (h : JumpFormula E F R g q w φ)
    (hm : Hermitian E (R ∘ φ) (pull F g ∘ φ) (pull F q ∘ φ) μ mix) :
    PrincipalPairing μ (fun j => 2*π*R (φ j)) (q ∘ φ) := by
  intro f hd hf
  obtain ⟨χ,M,hc,hM,hb,ht⟩ := h f hd hf
  refine ⟨fun j => volumePair E (R (φ j)) f χ (pull F g (φ j)) (pull F q (φ j)),
    fun j => wallPair E (R (φ j)) f χ (pull F g (φ j)) (pull F w (φ j)),M,hM,hb,?_⟩
  have hh := (hm.principal hd hf hc).sub ht
  simp only [Function.comp_apply,sub_sub_cancel,sub_zero] at hh
  exact hh

end Stacks.Micro
