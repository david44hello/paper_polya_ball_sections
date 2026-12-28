-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.MicroObserved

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

abbrev Base (d : ℕ) := ℝ × Euc d

/-- Left quantization from Burq, Dehman and Le Rousseau I, (5.4).
The position and momentum variables are ordered as in Phase.
Here l = 1/(2πh). -/
def opKernel (l : ℝ) (f : Phase d → ℝ) (x y : Base d) :=
  (l:ℂ)^(d+1) * ∫ p : Base d,
    Complex.exp (↑(2*π*l*((x.1-y.1)*p.1 + ⟪x.2-y.2,p.2⟫)) * Complex.I) *
      (f ((x.1,x.2,p.2),p.1) : ℂ)

def pairing (l : ℝ) (f : Phase d → ℝ) (u v : ℝ → Euc d → ℂ) :=
  ∫ x : Base d, (∫ y : Base d, opKernel l f x y * u y.1 y.2) * conj (v x.1 x.2)

def localizeField (χ : Base d → ℝ) (u : ℝ → Euc d → ℂ) (t : ℝ) (x : Euc d) :=
  (χ (t,x) : ℂ) * u t x

def physical (E : Set (Euc d)) (l : ℝ) (q : ℝ → Euc d → ℂ) (t : ℝ) (x : Euc d) :=
  -((2*π*l:ℝ):ℂ)⁻¹ * E.indicator (q t) x

def Cutoff (f : Phase d → ℝ) (χ : Base d → ℝ) :=
  Weight χ ∧ (∀ z ∈ tsupport f, ∀ᶠ p in 𝓝 (z.1.1,z.1.2.1), χ p = 1)

/-- Two entries of the Hermitian defect matrix. Use the conjugate
of entry (1,0) for the imaginary part of entry (0,1) on real symbols.
The source is restricted to the domain before extending by zero. -/
def Hermitian (E : Set (Euc d)) (R : ℕ → ℝ) (g q : ℕ → ℝ → Euc d → ℂ)
    (μ : Measure (Phase d)) (mix : (Phase d → ℝ) → ℝ) :=
  ∀ f : Phase d → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
    ∀ χ : Base d → ℝ, Cutoff f χ →
      Tendsto (fun j => pairing (R j) f (localizeField χ (g j)) (g j)) atTop
        (𝓝 ((∫ z, f z ∂μ) : ℂ)) ∧
      Tendsto (fun j => -(pairing (R j) f (localizeField χ
        (physical E (R j) (q j))) (g j)).im) atTop (𝓝 (mix f))

theorem Hermitian.mixed {mix : (Phase d → ℝ) → ℝ}
    (h : Hermitian E (R ∘ φ) (pull F g ∘ φ) (pull F q ∘ φ) μ mix) :
    MixedLimit F q φ mix := by
  intro f hd hf χ hχ hn
  refine ⟨fun j w => -(pairing (R (φ j)) f (physical E (R (φ j)) w)
    (pull F g (φ j))).im,?_,?_⟩
  · intro j
    have he : physical E (R (φ j)) 0 = 0 := by
      funext t x
      by_cases hx : x ∈ E <;> simp [physical,hx]
    simp [pairing,he]
  refine (h f hd hf χ ⟨hχ,hn⟩).2.congr' (.of_forall fun j => ?_)
  have he : localizeField χ (physical E (R (φ j)) (pull F q (φ j))) =
      physical E (R (φ j)) (fun t x => (χ (t,x):ℂ)*q (φ j) t (F.e (φ j) x)) := by
    funext t x
    by_cases hx : x ∈ E <;> simp [localizeField,physical,hx,pull] <;> ring
  simp only [Function.comp_apply,he]

end Stacks.Micro
