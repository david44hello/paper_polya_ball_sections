-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.MicroGraphNorm

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Metric
open scoped ContDiff RealInnerProductSpace FourierTransform
namespace Stacks.Micro
variable {d : ℕ} {ψ : ℝ → ℝ} {A C δ l τ : ℝ}

variable {E : Set (Euc d)} {r : ℝ} {I : Finset ℕ} {L : ℕ → ℝ} {u f : ℕ → Euc d → ℝ}
    {M : ℝ} {Q : (ℕ → ℝ) → ℝ}

/-- The trace of a real linear combination is controlled by its
Dirichlet graph norm. Q denotes squared L² boundary mass. -/
def TraceControl (I : Finset ℕ) (L : ℕ → ℝ) (u f : ℕ → Euc d → ℝ)
    (M : ℝ) (Q : (ℕ → ℝ) → ℝ) :=
  ∀ c : ℕ → ℝ, 0 ≤ Q c ∧ Q c ≤ M * (sumPower I c u + sumPower I c (imageMode L u f))

def reading (A : ℝ) (I : Finset ℕ) (u : ℕ → Euc d → ℝ) (Q : (ℕ → ℝ) → ℝ) (c : ℕ → ℝ) :=
  A^2 * sumPower I c u + Q c

theorem Component.reading_le (h : Component E r A C I L u f)
    (hq : TraceControl I L u f M Q) (hm : 0 ≤ M) (ha : 1 ≤ A) (c : ℕ → ℝ) :
    reading A I u Q c ≤ (1+2*M)*filteredSize I L u f A c := by
  have hh (b : ℕ → ℝ) (w : ℕ → Euc d → ℝ) : 0 ≤ sumPower I b w :=
    integral_nonneg fun _ => sq_nonneg _
  have hb := mul_le_mul_of_nonneg_left (h.graphNorm c) hm
  have hu := mul_le_mul_of_nonneg_left (one_le_pow₀ ha (n := 2))
    (mul_nonneg hm (hh c u))
  unfold reading filteredSize
  linarith only [hb,hu,(hq c).2,hh c f,hh (fun i => c i*L i^2) u,mul_nonneg hm (hh c u)]

structure TracePair (W : Expansion E r A C) (M : ℝ) where
  realNorm : (ℕ → ℝ) → ℝ
  imagNorm : (ℕ → ℝ) → ℝ
  realEst : TraceControl W.I W.L W.u W.f M realNorm
  imagEst : TraceControl W.I W.L W.z W.h M imagNorm

namespace TracePair
variable {W : Expansion E r A C} (T : TracePair W M)

def combined (c : ℕ → ℝ) :=
  reading A W.I W.u T.realNorm c + reading A W.I W.z T.imagNorm c

def power (ψ : ℝ → ℝ) (τ : ℝ) :=
  (T.combined (fun i => (toneFT ψ A (W.L i) τ).re) +
    T.combined (fun i => (toneFT ψ A (W.L i) τ).im)) / A

theorem bound (hM : 0 ≤ M) (hA : 1 ≤ A) (ψ : ℝ → ℝ) (τ : ℝ) :
    T.power ψ τ ≤ (1+2*M) * W.temporalMajorant ψ τ := by
  have hh (c) : T.combined c ≤ (1+2*M) * W.combined c := by
    rw [combined,Expansion.combined,mul_add]
    exact add_le_add (W.realPart.reading_le T.realEst hM hA _)
      (W.imagPart.reading_le T.imagEst hM hA _)
  rw [power,Expansion.temporalMajorant,← mul_div_assoc,mul_add]
  exact div_le_div_of_nonneg_right (add_le_add (hh _) (hh _)) (by positivity)

theorem nonnegative (hA : 1 ≤ A) (ψ : ℝ → ℝ) (τ : ℝ) : 0 ≤ T.power ψ τ := by
  have hh (c) : 0 ≤ T.combined c :=
    add_nonneg (add_nonneg (mul_nonneg (sq_nonneg A) (integral_nonneg fun _ => sq_nonneg _))
      (T.realEst c).1) (add_nonneg (mul_nonneg (sq_nonneg A)
        (integral_nonneg fun _ => sq_nonneg _)) (T.imagEst c).1)
  exact div_nonneg (add_nonneg (hh _) (hh _)) (by positivity)

end TracePair
end Stacks.Micro
