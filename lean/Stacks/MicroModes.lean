-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.MicroZero

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Packets Stacks.FreeWave Metric
open scoped ContDiff RealInnerProductSpace
namespace Stacks.Micro
variable {d : ℕ} {D E : Set (Euc d)} {k r : ℝ} (S : Patch.Spectrum D k)
variable {χ v u : Euc d → ℝ} {g : Fin d → Euc d → ℝ}

open Stacks.Short
variable {A C : ℝ} {I : Finset ℕ} {l c : ℕ → ℝ} {u₀ u₁ : ℕ → Euc d → ℝ}

/-- Frequency localized Dirichlet waves, with an allowed forcing
term away from the observation ball. Modes need not be eigenmodes. -/
structure Component (E : Set (Euc d)) (r A C : ℝ)
    (I : Finset ℕ) (l : ℕ → ℝ) (u f : ℕ → Euc d → ℝ) : Prop where
  condition : ∀ i ∈ I, ZeroBoundary E (u i)
  source : ∀ i ∈ I, MemLp (f i) 2
  homogeneous : ∀ i ∈ I, ∀ x : Euc d, ‖x‖ < r → f i x = 0
  equation : ∀ i ∈ I, ∀ v ∈ testFunctions E,
    (∫ x, u i x * lap v x) + (l i)^2 * (∫ x, u i x * v x) = ∫ x, f i x * v x
  size : ∀ a : ℕ → ℝ, (∀ i ∈ I, |a i| ≤ 1) →
    mass (fun x => ∑ i ∈ I, a i * u i x) ≤ C ∧
    mass (fun x => ∑ i ∈ I, a i * f i x) ≤ C*A^2

def oscillate (I : Finset ℕ) (l : ℕ → ℝ) (u : ℕ → Euc d → ℝ) (t : ℝ) (x : Euc d) :=
  ∑ i ∈ I, Real.cos (l i*t) * u i x

def Forced (E : Set (Euc d)) (r A C : ℝ) (g : ℝ → Euc d → ℂ) :=
  ∃ (I : Finset ℕ) (l : ℕ → ℝ) (u z f h : ℕ → Euc d → ℝ),
    (∀ i ∈ I, l i ∈ Icc (A/2) (2*A)) ∧
    Component E r A C I l u f ∧ Component E r A C I l z h ∧
    ∀ t, g t = pair (oscillate I l u t) (oscillate I l z t)

theorem ZeroBoundary.scale (h : ZeroBoundary E u) (a : ℝ) :
    ZeroBoundary E (fun x => a * u x) := by
  obtain ⟨z,hz,hg⟩ := h
  have hs {f : ℕ → Euc d → ℝ} {u : Euc d → ℝ} (hf : LimitL2 f u) :
      LimitL2 (fun n x => a*f n x) (fun x => a*u x) := by
    refine ⟨fun i => (hf.1 i).const_mul _,hf.2.1.const_mul _,?_⟩
    have ht := hf.2.2.const_mul (a^2)
    rw [mul_zero] at ht
    refine ht.congr' (.of_forall fun n => ?_)
    unfold mass
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun x => by simp only [Pi.sub_apply,← mul_sub,mul_pow])
  refine ⟨fun n => a • z n,hs hz,fun i => ?_⟩
  obtain ⟨p,hp⟩ := hg i
  have he n : pd i (a • z n).val = fun x => a * pd i (z n).val x := by
    funext x
    change pd i (a • (z n).val) x = _
    rw [pd,fderiv_const_smul ((z n).property.1.differentiable (by simp) x)]
    rfl
  refine ⟨fun x => a * p x,?_⟩
  simp_rw [he]
  exact hs hp

theorem band_range (hA : 1 ≤ A) (j : ℕ) (hj : j ∈ band S A) :
    Real.sqrt (dirichletEig0 D j) ∈ Icc (A/2) (2*A) := by
  obtain ⟨hl,hu⟩ := (mem_band S j).mp hj
  rw [mem_Icc,Real.le_sqrt (by positivity) (dirichletEig0_nonneg _ _),
    Real.sqrt_le_left (by positivity)]
  exact ⟨by linarith,hu⟩

end Stacks.Micro
