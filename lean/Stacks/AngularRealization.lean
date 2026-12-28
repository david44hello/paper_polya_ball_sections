-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Stacks.PairProbe
public import Stacks.ProfileInterval
public import Stacks.AngularEnergy
public import Stacks.Solid
public import Stacks.Compression
@[expose] public noncomputable section
open Drum MeasureTheory Set Filter Topology Metric Real
open scoped ENNReal RealInnerProductSpace FourierTransform ComplexConjugate
namespace Stacks.Angular
open Stacks.Stationary
variable {n l m : ℕ} {R a : ℝ} {F G : ℂ → ℂ}


/-- Angular profile selection. No variational or spectral assertion is
required. Both projections are taken against the same homogeneous
polynomial and complex scalar. -/
def Profiles (n : ℕ) : Prop :=
  ∀ a : ℝ, 0 < a → ∀ c : Euc n, ∀ R : ℝ, 0 < R → ∀ v z : Projection.H n,
    Inside c R v → v ≠ 0 → Inside c R z →
    ∃ (l : ℕ) (x : Euc n) (δ : ℂ) (F G : ℂ → ℂ),
      Match a c x δ l (signal v) (signal z) F G ∧
      Differentiable ℂ F ∧ Differentiable ℂ G ∧
      (∀ t : ℝ, (F t).im = 0) ∧ (∀ t : ℝ, (G t).im = 0) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ w : ℂ,
        ‖F (w^2)‖ ≤ C * Real.exp (a*R*|w.im|) ∧
        ‖G (w^2)‖ ≤ C * Real.exp (a*R*|w.im|)) ∧
      ¬((∀ q, F q = 0) ∧ (∀ q, G q = 0))

theorem extraction (hn : 1 ≤ n) (h : Profiles n) : Extraction n := by
  intro a ha c R hr v z hv hnz hz
  obtain ⟨l,x,δ,F,G,hm,hf,hg,h1,h2,hb,hne⟩ := h a ha c R hr v z hv.2 hnz hz
  exact ⟨l,x,δ,F,G,hm,⟨hf,hg,h1,h2,hb,
    energy hn ha hr hv hz hf.continuous hg.continuous h1 h2 hm⟩,hne⟩

theorem waves (hn : 1 ≤ n) : Waves n := by
  intro a R ha hr c x l F hf
  have hh := Solid.variation hn ha (mul_pos ha hr) c x l hf
  rw [mul_div_cancel_left₀ _ ha.ne'] at hh
  exact hh

/-- Theorem 1.3 given angular profiles. -/
theorem ball_estimate (hn : 1 ≤ n) (p : Profiles n) : Ball.Estimate n :=
  estimate hn (extraction hn p) (waves hn)

/-- Both conclusions of Theorem 1.1 given the angular profile construction. -/
theorem main (hn : 1 ≤ n) (p : Profiles n) {U : Set (Euc (n+1))}
    (hu : IsFiniteVolOpen U) (hb : Ellipsoid.BallSections U) :
    Ellipsoid.StrictCount U ∧ Ellipsoid.StrictEigenvalues U :=
  (Compression.cardinality (d := n+1) (ball_estimate hn p)
    (by omega) U hu hb).conclusions (by omega) hu

end Stacks.Angular
