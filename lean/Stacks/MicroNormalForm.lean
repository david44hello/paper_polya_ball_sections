-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.MicroTimeIntegral

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Packets Stacks.Billiard Metric
open scoped ContDiff RealInnerProductSpace FourierTransform
namespace Stacks.Micro
variable {d : ℕ} {E : Set (Euc d)} {r C : ℝ}
    {A R : ℕ → ℝ} {μ : Measure (Phase d)} {ν : Measure (Impact d)}
    {P Q : ℕ → (ℝ → ℝ) → ℝ → ℝ}
    {F : MovingFrame d} {g q : ℕ → ℝ → Euc d → ℂ} {φ : ℕ → ℕ}

variable {I : Finset ℕ} {L : ℕ → ℝ} {u z : ℕ → Euc d → ℝ}
    {v w : Euc d → ℝ} {a M : ℝ} {ψ : ℝ → ℝ} {σ : Measure (Euc d)}

open scoped ENNReal

/-- Boundary measure in the diameter convention. Its constant
dimensional conversion to Euclidean area appears in Green's identity. -/
def boundaryArea (E : Set (Euc d)) : Measure (Euc d) :=
  (μH[((d-1:ℕ):ℝ)]).restrict (frontier E)

/-- Identify the inward normal derivative by Green's second identity
against arbitrary smooth compactly supported ambient tests. -/
def InwardDerivative (E : Set (Euc d)) (u laplace v : Euc d → ℝ) :=
  MemLp v 2 (boundaryArea E) ∧
  ∀ f ∈ testFunctions univ,
    (∫ x in E, u x * FreeWave.lap f x - laplace x * f x) =
      unitBallVol (d-1) / 2^(d-1) * ∫ x, v x * f x ∂boundaryArea E

structure NormalData (W : Expansion E r a C) (M : ℝ) where
  p : ℕ → Euc d → ℝ
  s : ℕ → Euc d → ℝ
  first : ∀ i ∈ W.I, InwardDerivative E (W.u i) (imageMode W.L W.u W.f i) (p i)
  second : ∀ i ∈ W.I, InwardDerivative E (W.z i) (imageMode W.L W.z W.h i) (s i)
  graph₁ : TraceControl W.I W.L W.u W.f M (realPower (boundaryArea E) W.I p)
  graph₂ : TraceControl W.I W.L W.z W.h M (realPower (boundaryArea E) W.I s)

namespace NormalData
variable {W : Expansion E r a C} (T : NormalData W M)

def readings : TracePair W M :=
  ⟨realPower (boundaryArea E) W.I T.p,realPower (boundaryArea E) W.I T.s,T.graph₁,T.graph₂⟩

/-- The sum of the angular frequency densities of the displacement
and the scaled normal derivative. Both include the Fourier Jacobian a.
The common factor 1/(2π) is omitted. -/
def observation (ψ : ℝ → ℝ) (τ : ℝ) :=
  a * timePower volume ψ a W.fieldAt τ +
    timePower (boundaryArea E) ψ a (pulseSum W.I W.L T.p T.s) τ / a

theorem observation_nonneg (ha : 1 ≤ a) (ψ : ℝ → ℝ) (τ : ℝ) : 0 ≤ T.observation ψ τ := by
  have hi (σ : Measure (Euc d)) (U : ℝ → Euc d → ℂ) : 0 ≤ timePower σ ψ a U τ :=
    integral_nonneg fun _ => sq_nonneg _
  exact add_nonneg (mul_nonneg (by positivity) (hi _ _)) (div_nonneg (hi _ _) (by positivity))

theorem observation_bound (ha : 1 ≤ a) (hψ : Weight ψ) (τ : ℝ) :
    T.observation ψ τ ≤ 2 * T.readings.power ψ τ := by
  let p := fun i => (toneFT ψ a (W.L i) τ).re
  let q := fun i => (toneFT ψ a (W.L i) τ).im
  have hi : timePower volume ψ a W.fieldAt τ ≤ 2 *
      ((sumPower W.I p W.u + sumPower W.I p W.z) +
        (sumPower W.I q W.u + sumPower W.I q W.z)) :=
    timePower_le (L := W.L) W.realPart.data W.imagPart.data hψ a τ
  have hb := timePower_le (L := W.L) (u := T.p) (z := T.s) (I := W.I)
    (fun i hi => (T.first i hi).1) (fun i hi => (T.second i hi).1) hψ a τ
  have hp : 0 < a := by positivity
  rw [observation,TracePair.power,← mul_div_assoc,le_div_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne']
  unfold TracePair.combined reading
  dsimp only [readings]
  dsimp only at hb
  unfold p q at hi
  linarith only [mul_le_mul_of_nonneg_left hi (sq_nonneg a),hb]

end NormalData
end Stacks.Micro
